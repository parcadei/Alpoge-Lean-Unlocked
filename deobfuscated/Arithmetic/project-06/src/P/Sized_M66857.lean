module
public import P.PolynomialSizeBounds_M02302
import P.CoefficientHeightMonomialLe_M81379

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.FiniteIndexData w_arith.V.local_taylor_congruence
    w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section CommonModulusApproximation_1
variable {σ : Type}

private def iterated_polynomial_size (q : Polynomial (MvPolynomial σ ℤ)) : ℕ := ∑ k ∈ q.support, coefficient_height (q.coeff k)

private theorem polynomial_size_eq_sum_of_support_subset {q : Polynomial (MvPolynomial σ ℤ)} {t : Finset ℕ}
    (h : q.support ⊆ t) : iterated_polynomial_size q = ∑ k ∈ t, coefficient_height (q.coeff k) := by
  unfold iterated_polynomial_size
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [Polynomial.notMem_support_iff.1 hk, coefficient_height_zero]

private theorem coefficient_height_option_coeff_le (q : Polynomial (MvPolynomial σ ℤ)) (k : ℕ) :
    coefficient_height (q.coeff k) ≤ iterated_polynomial_size q := by
  by_cases hk : k ∈ q.support
  · exact Finset.single_le_sum (f := fun k => coefficient_height (q.coeff k)) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.1 hk, coefficient_height_zero]
    exact Nat.zero_le _

private theorem nested_polynomial_size_add_le (p q : Polynomial (MvPolynomial σ ℤ)) :
    iterated_polynomial_size (p + q) ≤ iterated_polynomial_size p + iterated_polynomial_size q := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset (Polynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    polynomial_size_eq_sum_of_support_subset (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    polynomial_size_eq_sum_of_support_subset (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact coefficient_height_add_le _ _

private theorem polynomial_size_sum_le_1 {ι : Type} (t : Finset ι) (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    iterated_polynomial_size (∑ i ∈ t, f i) ≤ ∑ i ∈ t, iterated_polynomial_size (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [iterated_polynomial_size]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (nested_polynomial_size_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem polynomial_size_monomial_le (n : ℕ) (P : MvPolynomial σ ℤ) :
    iterated_polynomial_size (Polynomial.monomial n P) ≤ coefficient_height P := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset (Polynomial.support_monomial_subset n P), Finset.sum_singleton,
    Polynomial.coeff_monomial_same]

private theorem nested_polynomial_size_mul_le (p q : Polynomial (MvPolynomial σ ℤ)) :
    iterated_polynomial_size (p * q) ≤ iterated_polynomial_size p * iterated_polynomial_size q := by
  calc iterated_polynomial_size (p * q)
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, coefficient_height (p.coeff i) * coefficient_height (q.coeff j) := by
        rw [Polynomial.mul_eq_sum_sum]
        refine (polynomial_size_sum_le_1 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [Polynomial.sum_def]
        refine (polynomial_size_sum_le_1 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact (polynomial_size_monomial_le _ _).trans (coefficient_height_mul_le _ _)
    _ = iterated_polynomial_size p * iterated_polynomial_size q := by unfold iterated_polynomial_size; rw [Finset.sum_mul_sum]

private def Sized_1 (d t w : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ d ∧ (∀ k, (q.coeff k).totalDegree ≤ t) ∧ iterated_polynomial_size q ≤ 2 ^ w

private theorem Sized_1.mono {d t w d' t' w' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : Sized_1 d t
    w q)
    (hd : d ≤ d') (ht : t ≤ t') (hw : w ≤ w') : Sized_1 d' t' w' q :=
  ⟨h.1.trans hd, fun k => (h.2.1 k).trans ht, h.2.2.trans (Nat.pow_le_pow_right two_pos hw)⟩

private theorem Sized_1.mul {d t w d' t' w' : ℕ} {p q : Polynomial (MvPolynomial σ ℤ)} (h : Sized_1 d t
    w p)
    (h' : Sized_1 d' t' w' q) : Sized_1 (d + d') (t + t') (w + w') (p * q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1), fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_mul]
    exact totalDegree_finsetSum_le fun x _ =>
      (totalDegree_mul _ _).trans (Nat.add_le_add (h.2.1 _) (h'.2.1 _))
  · rw [pow_add]
    exact (nested_polynomial_size_mul_le p q).trans (Nat.mul_le_mul h.2.2 h'.2.2)

private theorem sized_const {t w : ℕ} {P : MvPolynomial σ ℤ} (ht : P.totalDegree ≤ t) (hw : coefficient_height P ≤
    2 ^ w) :
    Sized_1 0 t w (Polynomial.C P) := by
  refine ⟨(Polynomial.natDegree_C P).le, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_C]
    split_ifs
    exacts [ht, by simp]
  · rw [← Polynomial.monomial_zero_left]
    exact (polynomial_size_monomial_le 0 P).trans hw

private theorem Sized_1.pow {d t w : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : Sized_1 d t w q) (n :
    ℕ) :
    Sized_1 (n * d) (n * t) (n * w) (q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, ← Polynomial.C_1]
    simpa using sized_const (σ := σ) (t := 0) (w := 0) (P := 1) (by simp) (by rw [coefficient_height_one]; simp)
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul h).mono (Nat.succ_mul n d).ge (Nat.succ_mul n t).ge (Nat.succ_mul n w).ge

private theorem sized_of_height_bound {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : height_polynomial_bound g
    q) :
    Sized_1 g g (2 * g) q := by
  refine ⟨h.1, fun k => (h.2 k).1, ?_⟩
  calc iterated_polynomial_size q = ∑ k ∈ Finset.range (g + 1), coefficient_height (q.coeff k) :=
        polynomial_size_eq_sum_of_support_subset fun k hk => Finset.mem_range.2
          (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans h.1))
    _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => (h.2 k).2
    _ = (g + 1) * 2 ^ g := by simp
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem Sized_1.height_bound_of_sized {d t w B : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : Sized_1 d t
    w q)
    (hd : d ≤ B) (ht : t ≤ B) (hw : w ≤ B) : height_polynomial_bound B q :=
  ⟨h.1.trans hd, fun k => ⟨(h.2.1 k).trans ht,
    ((coefficient_height_option_coeff_le q k).trans h.2.2).trans (Nat.pow_le_pow_right two_pos hw)⟩⟩

private theorem coefficient_height_rename_le {α β : Type} (f : α → β) (P : MvPolynomial α ℤ) :
    coefficient_height (rename f P) ≤ coefficient_height P := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (coefficient_height_sum_le_2 _ _).trans ?_
  change _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs
  exact Finset.sum_le_sum fun a _ => by rw [rename_monomial, coefficient_height_monomial_le]

private theorem Sized_1.sized_rename {τ : Type} (e : σ → τ) {d t w : ℕ} {q : Polynomial (MvPolynomial σ
    ℤ)}
    (h : Sized_1 d t w q) : Sized_1 d t w (q.map (rename e).toRingHom) := by
  refine ⟨Polynomial.natDegree_map_le.trans h.1, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (totalDegree_rename_le _ _).trans (h.2.1 k)
  · refine le_trans ?_ h.2.2
    rw [polynomial_size_eq_sum_of_support_subset (Polynomial.support_map_subset _ q)]
    exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_map]; exact coefficient_height_rename_le _ _

private theorem coefficient_height_X (i : σ) : coefficient_height (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, coefficient_height_monomial_le]
  rfl

end CommonModulusApproximation_1

section Construction
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ}

private def map_relation_term (η : Type) : γ ⊕ Fin s → γ ⊕ (Fin s ⊕ η) := Sum.map id Sum.inl

private def recursive_witt_coordinate_polynomial (η : Type) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  q.map (rename (map_relation_term η)).toRingHom

private def indexed_monomial (k : η → ℕ) : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ := ∏ j, X (Sum.inr (Sum.inr j))
    ^ k j

private def auxiliary_variable_extension (η : Type) [Fintype η] (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ :=
  rename (map_relation_term η) dl ^ (g + 2) * indexed_monomial (fun _ => g * g + g + 1)

private def auxiliary_variable_polynomial_transform (𝓜 : ProjectiveImageCriterion γ s Φ Unit) (g : ℕ) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  recursive_witt_coordinate_polynomial η (𝓜.el φ₁) ^ a₁ * recursive_witt_coordinate_polynomial η (𝓜.el φ₂) ^ a₂ *
    Polynomial.C (rename (map_relation_term η) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
      indexed_monomial fun j => (k j + (g * g + g + 1 : ℕ)).toNat)

private def laurent_polynomial_parameters (𝓜 : ProjectiveImageCriterion γ s Φ Unit) (𝒞 : LaurentExponentData Φ η ψ ζ) (b D g : ℕ) :
    SeparatingFormFamily γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ) where
  D := auxiliary_variable_extension η 𝓜.dl g
  W := recursive_witt_coordinate_polynomial η 𝓜.W
  z f := Sum.elim (fun i => (𝒞.z f.1 i).elim 0 fun μ => auxiliary_variable_polynomial_transform 𝓜 g μ.1 1 μ.1 0 μ.2)
    fun o => o.elim (auxiliary_variable_polynomial_transform 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) fun φ => auxiliary_variable_polynomial_transform 𝓜 g φ 1 (𝓜.inv f.2) 1 0
  β f := auxiliary_variable_polynomial_transform 𝓜 g (𝒞.β f.1).1 b f.2 D fun j => (b : ℤ) * (𝒞.β f.1).2 j
  monic := 𝓜.monic.1.map _

section Values
variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ η → S)

omit [Fintype η] in
private theorem eval_nested_rename_left_1 (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    eval_nested_mv_polynomial c x (rename (map_relation_term η) P) = eval_nested_mv_polynomial c (fun l => x (.inl l)) P := by
  have h : Sum.elim c x ∘ map_relation_term η = Sum.elim c fun l => x (.inl l) := by
    funext i
    rcases i with i | i <;> rfl
  simp only [eval_nested_mv_polynomial, coe_eval₂Hom, eval₂_rename, h]

omit [Fintype η] in
private theorem eval_nested_substitution (Θ : S) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    eval_polynomial_mv_polynomial c x Θ (recursive_witt_coordinate_polynomial η q) = eval_polynomial_mv_polynomial c (fun l => x (.inl l)) Θ q := by
  unfold eval_polynomial_mv_polynomial recursive_witt_coordinate_polynomial
  rw [Polynomial.eval₂_map, show (eval_nested_mv_polynomial c x).comp (rename (map_relation_term η)).toRingHom =
    eval_nested_mv_polynomial c (fun l => x (.inl l)) from RingHom.ext fun P => eval_nested_rename_left_1 c x P]

private theorem eval_indexed_monomial (k : η → ℕ) : eval_nested_mv_polynomial c x (indexed_monomial k) = ∏ j, x (.inr j) ^ k j := by
  simp only [indexed_monomial, map_prod, map_pow, eval_nested_mv_polynomial, eval₂Hom_X', Sum.elim_inr]

private theorem eval_denominator_extension (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    eval_nested_mv_polynomial c x (auxiliary_variable_extension η dl g) =
      eval_nested_mv_polynomial c (fun l => x (.inl l)) dl ^ (g + 2) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
  rw [auxiliary_variable_extension, map_mul, map_pow, eval_nested_rename_left_1, eval_indexed_monomial]

omit [Fintype η] in
private theorem eval_nested_mul (Θ : S) (p q : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) :
    eval_polynomial_mv_polynomial c x Θ (p * q) = eval_polynomial_mv_polynomial c x Θ p * eval_polynomial_mv_polynomial c x Θ q := Polynomial.eval₂_mul _ _

omit [Fintype η] in
private theorem eval_nested_pow_1 (Θ : S) (p : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) (n : ℕ) :
    eval_polynomial_mv_polynomial c x Θ (p ^ n) = eval_polynomial_mv_polynomial c x Θ p ^ n := Polynomial.eval₂_pow _ _ _

omit [Fintype η] in
private theorem eval_nested_const (Θ : S) (P : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :
    eval_polynomial_mv_polynomial c x Θ (Polynomial.C P) = eval_nested_mv_polynomial c x P := Polynomial.eval₂_C _ _

variable (u : η → Sˣ) (hx : ∀ j, x (.inr j) = u j) (Θ : S) (v : Φ → S)
include hx

omit [Fintype η] in
private theorem unit_zpow_mul_pow {M : ℕ} (k : η → ℤ) (hk : ∀ j, 0 ≤ k j + M) (j : η) :
    ((u j ^ k j : Sˣ) : S) * x (.inr j) ^ M = x (.inr j) ^ (k j + M).toNat := by
  rw [hx, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (hk j)]

private theorem nested_evaluation_bound (𝓜 : ProjectiveImageCriterion γ s Φ Unit) (g : ℕ)
    (wed_100 : ∀ f, eval_nested_mv_polynomial c (fun l => x (.inl l)) 𝓜.dl * v f = eval_polynomial_mv_polynomial c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, 0 ≤ k j + (g * g + g + 1 : ℕ)) :
    eval_polynomial_mv_polynomial c x Θ (auxiliary_variable_polynomial_transform 𝓜 g φ₁ a₁ φ₂ a₂ k) =
      eval_nested_mv_polynomial c x (auxiliary_variable_extension η 𝓜.dl g) * (v φ₁ ^ a₁ * v φ₂ ^ a₂ * ((∏ j, u j ^ k j : Sˣ) : S)) := by
  have height_bound_prod : ∏ j, x (.inr j) ^ (k j + (g * g + g + 1 : ℕ)).toNat =
      ((∏ j, u j ^ k j : Sˣ) : S) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
    rw [Units.coe_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (unit_zpow_mul_pow x u hx k hk j).symm
  have hK : eval_nested_mv_polynomial c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2) =
      eval_nested_mv_polynomial c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
        eval_nested_mv_polynomial c (fun l => x (.inl l)) 𝓜.dl ^ a₁ * eval_nested_mv_polynomial c (fun l => x (.inl l)) 𝓜.dl ^ a₂ := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [auxiliary_variable_polynomial_transform, eval_nested_mul, eval_nested_mul, eval_nested_pow_1, eval_nested_pow_1, eval_nested_const, eval_nested_substitution,
    eval_nested_substitution, map_mul, map_pow, eval_nested_rename_left_1, eval_indexed_monomial, eval_denominator_extension, ←
        wed_100, ← wed_100,
    height_bound_prod, hK]
  ring

variable [Fintype ψ] [Fintype ζ]

private theorem nested_evaluation_relation (𝓜 : ProjectiveImageCriterion γ s Φ Unit) (𝒞 : LaurentExponentData Φ η ψ ζ) {b D g : ℕ} (h𝒞 :
    𝒞.Pol_100 g)
    (h_loc_15673 : b + D ≤ g)
    (wed_100 : ∀ f, eval_nested_mv_polynomial c (fun l => x (.inl l)) 𝓜.dl * v f = eval_polynomial_mv_polynomial c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (f : ψ × Φ) :
    eval_polynomial_mv_polynomial c x Θ ((laurent_polynomial_parameters 𝓜 𝒞 b D g).β f) =
      eval_nested_mv_polynomial c x (auxiliary_variable_extension η 𝓜.dl g) * 𝒞.eval_unit_relation b D v u f := by
  have hk : ∀ j, 0 ≤ (b : ℤ) * (𝒞.β f.1).2 j + (g * g + g + 1 : ℕ) := by
    intro j
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  have ten_101 : ((∏ j, u j ^ (𝒞.β f.1).2 j : Sˣ) ^ b) = ∏ j, u j ^ ((b : ℤ) * (𝒞.β f.1).2 j) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  change eval_polynomial_mv_polynomial c x Θ (auxiliary_variable_polynomial_transform 𝓜 g (𝒞.β f.1).1 b f.2 D fun j => (b : ℤ) * (𝒞.β f.1).2 j) = _
  rw [nested_evaluation_bound c x u hx Θ v 𝓜 g wed_100 _ _ _ _ _ (by omega) hk]
  unfold LaurentExponentData.eval_unit_relation LaurentExponentData.local_exponent_sum_sub_correction eval_laurent_term_1
  rw [mul_pow, ← Units.val_pow_eq_pow_val, ten_101]
  ring

private theorem nested_evaluation_coordinate (𝓜 : ProjectiveImageCriterion γ s Φ Unit) (𝒞 : LaurentExponentData Φ η ψ ζ) {b D g : ℕ} (h𝒞 :
    𝒞.Pol_100 g)
    (wed_100 : ∀ f, eval_nested_mv_polynomial c (fun l => x (.inl l)) 𝓜.dl * v f = eval_polynomial_mv_polynomial c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    eval_polynomial_mv_polynomial c x Θ ((laurent_polynomial_parameters 𝓜 𝒞 b D g).z f i) =
      eval_nested_mv_polynomial c x (auxiliary_variable_extension η 𝓜.dl g) * 𝒞.unit_coordinate_assignment 𝓜.inv v u f i := by
  have h0 : ∀ j, 0 ≤ (0 : η → ℤ) j + (g * g + g + 1 : ℕ) := fun j => by
    rw [Pi.zero_apply, zero_add]
    exact Int.natCast_nonneg _
  rcases i with i | o
  · change eval_polynomial_mv_polynomial c x Θ ((𝒞.z f.1 i).elim 0 fun μ => auxiliary_variable_polynomial_transform 𝓜 g μ.1 1 μ.1 0 μ.2) = _ * 𝒞.eval2_pderiv_sum_smul_map v u
      f.1 i
    unfold LaurentExponentData.eval2_pderiv_sum_smul_map
    cases hz : 𝒞.z f.1 i with
    | none => simp [eval_polynomial_mv_polynomial]
    | some μ =>
      have hk : ∀ j, 0 ≤ μ.2 j + (g * g + g + 1 : ℕ) := by
        intro j
        have := (h𝒞.2 f.1 j).2 i μ hz
        have : g ≤ g * g + g + 1 := by omega
        omega
      simp only [Option.elim]
      rw [nested_evaluation_bound c x u hx Θ v 𝓜 g wed_100 _ _ _ _ _ (by omega) hk, eval_laurent_term_1]
      ring
  · cases o with
    | none =>
      change eval_polynomial_mv_polynomial c x Θ (auxiliary_variable_polynomial_transform 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) = _ * (1 * v (𝓜.inv f.2))
      rw [nested_evaluation_bound c x u hx Θ v 𝓜 g wed_100 _ _ _ _ _ (by omega) h0]
      simp
    | some φ =>
      change eval_polynomial_mv_polynomial c x Θ (auxiliary_variable_polynomial_transform 𝓜 g φ 1 (𝓜.inv f.2) 1 0) = _ * (v φ * v (𝓜.inv f.2))
      rw [nested_evaluation_bound c x u hx Θ v 𝓜 g wed_100 _ _ _ _ _ (by omega) h0]
      simp

end Values
end Construction

section Bounds
variable {γ Φ η ψ ζ : Type} [Fintype γ] [Fintype Φ] [Fintype η] {s : ℕ}

omit [Fintype γ] [Fintype Φ] in
private theorem indexed_monomial_degree (k : η → ℕ) :
    (indexed_monomial (γ := γ) (s := s) k).totalDegree ≤ ∑ j, k j :=
  (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one]))

omit [Fintype γ] [Fintype Φ] in
private theorem coefficient_height_indexed_monomial (k : η → ℕ) : coefficient_height (indexed_monomial (γ := γ) (s := s) k) ≤ 1 :=
  (coefficient_height_prod_le _ _).trans ((Finset.prod_le_prod fun j _ =>
    (coefficient_height_pow_le _ _).trans (by rw [coefficient_height_X, one_pow])).trans (by rw [Finset.prod_const_one]))

private theorem monomial_product_degree_and_height (𝓜 : ProjectiveImageCriterion γ s Φ Unit) {g : ℕ} (h_arg_14705 : projective_coset_condition g 𝓜) (r : ℕ) (k : η → ℕ)
    :
    (rename (map_relation_term η) 𝓜.dl ^ r * indexed_monomial k).totalDegree ≤ r * g + ∑ j, k j ∧
      coefficient_height (rename (map_relation_term η) 𝓜.dl ^ r * indexed_monomial k) ≤ 2 ^ (r * g) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ ((totalDegree_rename_le _ _).trans h_arg_14705.2.1.1))) (indexed_monomial_degree
        k)), ?_⟩
  calc _ ≤ coefficient_height (rename (map_relation_term η) 𝓜.dl ^ r) * coefficient_height (indexed_monomial (γ := γ) (s := s) k) :=
      coefficient_height_mul_le _ _
    _ ≤ (2 ^ g) ^ r * 1 := Nat.mul_le_mul ((coefficient_height_pow_le _ _).trans
        (Nat.pow_le_pow_left ((coefficient_height_rename_le _ _).trans h_arg_14705.2.1.2) r)) (coefficient_height_indexed_monomial k)
    _ = 2 ^ (r * g) := by rw [mul_one, ← pow_mul, mul_comm]

private theorem auxiliary_degree_sum_bound (𝓜 : ProjectiveImageCriterion γ s Φ Unit) {g : ℕ} (h_arg_14705 : projective_coset_condition g 𝓜) (φ₁ : Φ) (a₁ : ℕ)
    (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) :
    Sized_1 (a₁ * g + a₂ * g + 0)
      (a₁ * g + a₂ * g + ((g + 2 - a₁ - a₂) * g + ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat))
      (a₁ * (2 * g) + a₂ * (2 * g) + (g + 2 - a₁ - a₂) * g) (auxiliary_variable_polynomial_transform 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have h_le_2620 : ∀ f, Sized_1 g g (2 * g) (recursive_witt_coordinate_polynomial η (𝓜.el f)) := fun f =>
    (sized_of_height_bound (h_arg_14705.2.2.2.1 f)).sized_rename _
  have hC := monomial_product_degree_and_height 𝓜 h_arg_14705 (g + 2 - a₁ - a₂) fun j => (k j + (g * g + g + 1 : ℕ)).toNat
  exact (((h_le_2620 φ₁).pow a₁).mul ((h_le_2620 φ₂).pow a₂)).mul (sized_const hC.1 hC.2)

private theorem laurent_height_bound (𝓜 : ProjectiveImageCriterion γ s Φ Unit) {g : ℕ} (h_arg_14705 : projective_coset_condition g 𝓜)
    (hη : Fintype.card η ≤ g) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, (k j).natAbs ≤ g * g + g + 1) :
    height_polynomial_bound (8 * (g + 2) ^ 3) (auxiliary_variable_polynomial_transform 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have hsum : ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat ≤ g * (2 * (g * g + g + 1)) :=
    calc _ ≤ ∑ _j : η, 2 * (g * g + g + 1) := Finset.sum_le_sum fun j _ => by have := hk j; omega
      _ = Fintype.card η * (2 * (g * g + g + 1)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hη
  have hA : a₁ * g + a₂ * g ≤ (g + 2) * g := by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha
  have hR : (g + 2 - a₁ - a₂) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
  have hA2 : a₁ * (2 * g) + a₂ * (2 * g) = 2 * (a₁ * g + a₂ * g) := by ring
  have hP : (g + 2) * g + (g + 2) * g + g * (2 * (g * g + g + 1)) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  have hP' : 3 * ((g + 2) * g) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  refine (auxiliary_degree_sum_bound 𝓜 h_arg_14705 φ₁ a₁ φ₂ a₂ k).height_bound_of_sized ?_ ?_ ?_ <;> omega

private theorem bounded_auxiliary_variable_extension (𝓜 : ProjectiveImageCriterion γ s Φ Unit) {g : ℕ} (h_arg_14705 : projective_coset_condition g 𝓜)
    (hη : Fintype.card η ≤ g) : Bounded_1 (8 * (g + 2) ^ 3) (auxiliary_variable_extension η 𝓜.dl g) := by
  have h := monomial_product_degree_and_height (η := η) 𝓜 h_arg_14705 (g + 2) fun _ => g * g + g + 1
  have hsum : ∑ _j : η, (g * g + g + 1) ≤ g * (g * g + g + 1) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hη
  have hP : (g + 2) * g + g * (g * g + g + 1) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  exact ⟨h.1.trans (by omega), h.2.trans (Nat.pow_le_pow_right two_pos (by nlinarith))⟩

end Bounds

private theorem height_polynomial_bound_mono {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h :
    height_polynomial_bound a q)
    (hab : a ≤ b) : height_polynomial_bound b q :=
  ⟨h.1.trans hab, fun k => ⟨(h.2 k).1.trans hab, (h.2 k).2.trans (Nat.pow_le_pow_right two_pos
      hab)⟩⟩

private theorem combine_iterate_bounds {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (g : ℕ) : 8 * (g + 2) ^ 3 ≤ G' g
    := by
  obtain ⟨⟨hmono, h_le_3110⟩, h_loc_11490⟩ := h
  have homogeneous_component_eq_self_1 : ∀ y, y ≤ G y := fun y =>
    le_trans (by unfold power_growth_bound; exact le_trans (by omega) (Nat.le_self_pow (by positivity) (a + y +
        2)))
      (h_le_3110 y)
  have exists_strip_exp_power : ∀ n y, y ≤ G^[n] y := by
    intro n y
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (homogeneous_component_eq_self_1 _)
  have h_loc_9582 : 8 ≤ (g + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ g + 2 by
      omega) 3)
  have abv_100 : 6 ≤ (a + 10) ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by
      omega) 2)
  calc 8 * (g + 2) ^ 3 ≤ (g + 2) ^ 3 * (g + 2) ^ 3 := Nat.mul_le_mul_right _ h_loc_9582
    _ = (g + 2) ^ 6 := by ring
    _ ≤ (g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) abv_100
    _ ≤ power_growth_bound a g := Nat.pow_le_pow_left (by omega) _
    _ ≤ G g := h_le_3110 g
    _ ≤ G (G^[8] g) := hmono (exists_strip_exp_power 8 g)
    _ = G^[9] g := (Function.iterate_succ_apply' G 8 g).symm
    _ ≤ G' g := h_loc_11490 g

theorem integral_matrix_witness_computability : IntegralMatrixWitness computability_condition_1 := by
  intro a G G' exists_square_parameter_configuration γ Φ η ψ ζ _ _ _ _ _ s 𝓜 𝒞 b D g h_arg_14705 h𝒞 h_loc_15673
  have hN := combine_iterate_bounds exists_square_parameter_configuration g
  have hη : Fintype.card η ≤ g := by have := h𝒞.1; omega
  refine ⟨laurent_polynomial_parameters 𝓜 𝒞 b D g, ⟨?_, ?_, fun f i => ?_, fun f => ?_⟩, ?_, ?_, ?_⟩
  · have h := bounded_auxiliary_variable_extension 𝓜 h_arg_14705 hη
    exact ⟨h.1.trans hN, h.2.trans (Nat.pow_le_pow_right two_pos hN)⟩
  · have hg : 2 * g ≤ G' g :=
      le_trans (by have := Nat.le_self_pow (n := 3) (by norm_num) (g + 2); omega) hN
    exact ((sized_of_height_bound h_arg_14705.2.2.1).sized_rename _).height_bound_of_sized (by omega) (by omega) hg
  · refine height_polynomial_bound_mono ?_ hN
    rcases i with i | _ | φ
    · change height_polynomial_bound _ ((𝒞.z f.1 i).elim 0 fun μ => auxiliary_variable_polynomial_transform 𝓜 g μ.1 1 μ.1 0 μ.2)
      cases hz : 𝒞.z f.1 i with
      | none => exact ⟨by simp, fun k => ⟨by simp, by simp⟩⟩
      | some μ =>
        refine laurent_height_bound 𝓜 h_arg_14705 hη _ _ _ _ _ (by omega) fun j => ?_
        have := (h𝒞.2 f.1 j).2 i μ hz
        omega
    · exact laurent_height_bound 𝓜 h_arg_14705 hη _ _ _ _ _ (by omega) fun j => by simp
    · exact laurent_height_bound 𝓜 h_arg_14705 hη _ _ _ _ _ (by omega) fun j => by simp
  · refine height_polynomial_bound_mono (laurent_height_bound 𝓜 h_arg_14705 hη _ _ _ _ _ (by omega) fun j => ?_) hN
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  · intro I hI S _ c x Θ hc hD hW
    have hdl : eval_nested_mv_polynomial c (fun l => x (.inl l)) 𝓜.dl ≠ 0 := by
      intro h0
      apply hD
      change eval_nested_mv_polynomial c x (auxiliary_variable_extension η 𝓜.dl g) = 0
      rw [eval_denominator_extension, h0, zero_pow (by omega), zero_mul]
    have hW' : eval_polynomial_mv_polynomial c (fun l => x (.inl l)) Θ 𝓜.W = 0 := (eval_nested_substitution c x Θ
        𝓜.W).symm.trans hW
    obtain ⟨h1, -⟩ := hI S c _ Θ (fun f => eval_polynomial_mv_polynomial c (fun l => x (.inl l)) Θ (𝓜.el f) /
      eval_nested_mv_polynomial c (fun l => x (.inl l)) 𝓜.dl) hc (isUnit_iff_ne_zero.2 hdl) hW' fun f =>
          mul_div_cancel₀ _ hdl
    change eval_polynomial_mv_polynomial c x Θ (Polynomial.derivative (recursive_witt_coordinate_polynomial η 𝓜.W)) ≠ 0
    rw [recursive_witt_coordinate_polynomial, Polynomial.derivative_map, ← recursive_witt_coordinate_polynomial, eval_nested_substitution]
    exact h1.ne_zero
  · intro p _ n e c extended_function_family
    obtain ⟨m, A, P, h, hh, exists_weighted_homogeneous_monic_relation, h_loc_6647, hsum⟩ := extended_function_family
    choose R hR h_inj_100 using fun i => (h_loc_6647 i).2
    refine ⟨m, A, R, h, hh, exists_weighted_homogeneous_monic_relation, fun i => ⟨(h_loc_6647 i).1, hR i⟩, ?_⟩
    intro S _ _ _ x Θ β Z c' hD hW int_109 hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (padic_matrix_set_transform p) S).injective p
    have h_loc_14607 : IsUnit (eval_nested_mv_polynomial c' x (auxiliary_variable_extension η 𝓜.dl g)) := WittVector.isUnit_of_coeff_zero_ne_zero
        _ hD
    have h_loc_23688 := h_loc_14607
    rw [eval_denominator_extension] at h_loc_23688
    have hdl : IsUnit (eval_nested_mv_polynomial c' (fun l => x (.inl l)) 𝓜.dl) :=
      isUnit_of_dvd_unit (dvd_mul_of_dvd_left (dvd_pow_self _ (show g + 2 ≠ 0 by omega)) _) h_loc_23688
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => isUnit_of_dvd_unit (dvd_mul_of_dvd_right
      ((dvd_pow_self (x (.inr j)) (show g * g + g + 1 ≠ 0 by omega)).trans (Finset.dvd_prod_of_mem
          (fun j => x (.inr j) ^ (g * g + g + 1)) (Finset.mem_univ j))) _) h_loc_23688
    let u : η → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    let v : WittCoordinateLift p Φ S := fun f => ↑hdl.unit⁻¹ * eval_polynomial_mv_polynomial c' (fun l => x (.inl l)) Θ (𝓜.el f)
    have wed_100 : ∀ f, eval_nested_mv_polynomial c' (fun l => x (.inl l)) 𝓜.dl * v f =
        eval_polynomial_mv_polynomial c' (fun l => x (.inl l)) Θ (𝓜.el f) := fun f => by
      simp only [v]
      rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
    have exists_ad_nilpotent_eigenvector_of_row_pairings : WittCoordinatePoint 𝓜 p c (fun l => x (.inl l)) Θ v :=
      ⟨hdl, (eval_nested_substitution c' x Θ 𝓜.W).symm.trans hW, wed_100⟩
    refine ⟨fun i => ev (padic_matrix_set_transform p) _ v (P i), fun i f => ?_, hsum S _ Θ v exists_ad_nilpotent_eigenvector_of_row_pairings⟩
    change ev (padic_matrix_set_transform p) _ v (P i) = _
    rw [h_inj_100 i f S _ Θ v u exists_ad_nilpotent_eigenvector_of_row_pairings]
    have h_loc_10407 : β f = 𝒞.eval_unit_relation b D v u f :=
      h_loc_14607.mul_left_cancel ((hβ f).trans (nested_evaluation_relation c' x u hx Θ v 𝓜 𝒞 h𝒞 h_loc_15673 wed_100 f))
    have h_loc_5685 : ∀ i, Z f i = 𝒞.unit_coordinate_assignment 𝓜.inv v u f i := fun i => by
      have h1 : eval_nested_mv_polynomial c' x (auxiliary_variable_extension η 𝓜.dl g) * Z f i = eval_polynomial_mv_polynomial c' x Θ ((laurent_polynomial_parameters 𝓜 𝒞 b D
          g).z f i) :=
        int_109 f i
      rw [nested_evaluation_coordinate c' x u hx Θ v 𝓜 𝒞 h𝒞 wed_100 f i] at h1
      exact h_loc_14607.mul_left_cancel h1
    have h_loc_4560 : Z f = 𝒞.unit_coordinate_assignment 𝓜.inv v u f := funext h_loc_5685
    rw [h_loc_10407, h_loc_4560]
  · intro F _ c t ϑ v u hP x
    have hdl : eval_nested_mv_polynomial c t 𝓜.dl ≠ 0 := hP.1.ne_zero
    have hx : ∀ j, x (.inr j) = u j := fun j => rfl
    have wed_100 : ∀ f, eval_nested_mv_polynomial c (fun l => x (.inl l)) 𝓜.dl * v f =
        eval_polynomial_mv_polynomial c (fun l => x (.inl l)) ϑ (𝓜.el f) := hP.2.2
    have hD0 : eval_nested_mv_polynomial c x (auxiliary_variable_extension η 𝓜.dl g) ≠ 0 := by
      rw [eval_denominator_extension]
      exact mul_ne_zero (pow_ne_zero _ hdl)
        (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by rw [hx]; exact (u j).ne_zero))
    refine ⟨hD0, (eval_nested_substitution c x ϑ 𝓜.W).trans hP.2.1, fun f i => ?_, fun f => ?_⟩
    · rw [nested_evaluation_coordinate c x u hx ϑ v 𝓜 𝒞 h𝒞 wed_100 f i]
      exact mul_div_cancel_left₀ _ hD0
    · rw [nested_evaluation_relation c x u hx ϑ v 𝓜 𝒞 h𝒞 h_loc_15673 wed_100 f]
      exact mul_div_cancel_left₀ _ hD0

end w_arith.V.CoprimeSumHypotheses
