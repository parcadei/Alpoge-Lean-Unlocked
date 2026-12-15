import P.FinitePrimeHeight_M41134

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Weight
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ}

private theorem witt_coefficient_condition_prod {α : Type*} (t : Finset α) {γ : ℤ} {c : α → WittVector p S}
    (h : ∀ i ∈ t, MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (c i)) : MultivariatePolynomial_2.witt_coefficient_condition Φ (t.card * γ) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]; exact MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact ((h i (Finset.mem_insert_self _ _)).mul
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).ideal_morphism_transport (by push_cast; ring)

private theorem witt_coefficient_condition_det {n : Type*} [Fintype n] [DecidableEq n] {γ : ℤ}
    (M : Matrix n n (WittVector p S))
    (h : ∀ i j, MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (M i j)) : MultivariatePolynomial_2.witt_coefficient_condition Φ (Fintype.card n * γ) m M.det := by
  rw [Matrix.det_apply]
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun σ _ => ?_
  have hp := witt_coefficient_condition_prod (Φ := Φ) (m := m) Finset.univ fun i _ => h (σ i) i
  rw [Finset.card_univ] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.exi_106

private theorem witt_coefficient_condition_neg_one_pow (k : ℕ) : MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m ((-1 : WittVector p S) ^ k) :=
  ((MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer (p := p) (Φ := Φ) (m := m)).exi_106.pow k).ideal_morphism_transport (by simp)
end Weight

section h_arg_6145
variable {N : ℕ}

private theorem skip_index_injective (j : Fin N) : Function.Injective (skip_index j) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [skip_index] at h'
  ext
  split_ifs at h' <;> omega

private theorem exists_skip_index {j i : Fin N} (h : i ≠ j) : ∃ i' : Fin (N - 1), skip_index j i' = i := by
  have h1 : i.1 ≠ j.1 := fun e => h (Fin.ext e)
  have := i.2
  have := j.2
  by_cases hl : i.1 < j.1
  · refine ⟨⟨i.1, by omega⟩, Fin.ext ?_⟩
    simp only [skip_index]
    split_ifs <;> omega
  · refine ⟨⟨i.1 - 1, by omega⟩, Fin.ext ?_⟩
    simp only [skip_index]
    split_ifs <;> omega

private theorem skip_index_eq_succ_above {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 1 - 1)) :
    skip_index j i = j.succAbove i := by
  have hi : i.1 < n := i.2
  ext
  simp only [skip_index, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp_all
end h_arg_6145

private theorem sum_mul_signed_minor_zero {R : Type*} [CommRing R] {n : ℕ}
    (Y : Fin n → Fin (n + 1) → R) (b : Fin n) :
    ∑ i, Y b i * ((-1) ^ (i : ℕ) * Matrix.det (Matrix.of fun b' i' => Y b' (i.succAbove i'))) =
      0 := by
  have h0 : Matrix.det (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)) = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm
      (funext fun k => by simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ])
  rw [Matrix.det_succ_row_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)).submatrix Fin.succ
      i.succAbove =
      Matrix.of fun b' i' => Y b' (i.succAbove i') := by
    ext b' i'
    simp
  rw [hs]
  simp only [Matrix.of_apply, Fin.cons_zero]
  ring

section ObservableFiltrationHypotheses
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)

private theorem witt_condition_universal_polynomial (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l) :=
  (witt_coeff_universal_support (p := p) (dep := fun _ : ι => m + 1) (K := K) (n := m + 1) Finset.univ l m).ideal_morphism_transport
    (by simp)

omit [Fact p.Prime] in
private theorem polynomial_filtration_monotone_2 : Monotone (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F :=
  MultivariatePolynomial_2.monotone_weight_filtration _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem universal_polynomial_coeff_zero (l : ι) :
    (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff 0 =
      X (⟨(l, 0), Nat.succ_pos m⟩ : RelationTerm fun _ : ι => m + 1) := by
  simp [exists_universal_support_polynomial]
  rfl

private theorem witt_column_coeff_bound {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
      (witt_column p K m y j) :=
  ((witt_coefficient_condition_neg_one_pow (j : ℕ)).mul (witt_coefficient_condition_det _ fun _ _ => witt_condition_universal_polynomial p K m _)).ideal_morphism_transport (by simp)

omit [Fintype ι] [DecidableEq ι] in
private theorem witt_skip_index_coeff_zero {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    (witt_column p K m y j).coeff 0 = (-1) ^ (j : ℕ) *
      Matrix.det (Matrix.of fun b i =>
        (exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b (skip_index j i))).coeff 0) := by
  simp only [← WittVector.constantCoeff_apply, witt_column, map_mul, map_pow, map_neg, map_one,
      RingHom.map_det]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem column_minor_eq_witt_constant [CharP K p] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (column_minor_polynomial K y j) = (witt_column p K m y j).coeff 0 ^ p ^ m := by
  rw [witt_skip_index_coeff_zero, ← iterateFrobenius_def (p := p)]
  simp only [column_minor_polynomial, map_mul, map_pow, map_neg, map_one, AlgHom.map_det, RingHom.map_det]
  congr 2
  ext b i
  simp [disjoint_average_norm_dist_bounds, iterateFrobenius_def]

omit [Fintype ι] [DecidableEq ι] in
private theorem row_dot_witt_column_zero {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j₀ : Fin N)
    (b : Fin (N - 1)) :
    ∑ i, (exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b i)).coeff 0 * (witt_column p K m y i).coeff 0 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := j₀.pos; omega⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (sum_mul_signed_minor_zero (fun b i => (exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b i)).coeff 0) b)
  rw [witt_skip_index_coeff_zero]
  simp only [skip_index_eq_succ_above]

omit [Fintype ι] [DecidableEq ι] in
private theorem witt_column_constant_ne_zero {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) (j : Fin N) :
    (witt_column p K m y j).coeff 0 ≠ 0 := by
  rw [witt_skip_index_coeff_zero]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
  let f : Fin (N - 1) × Fin (N - 1) → RelationTerm fun _ : ι => m + 1 :=
    fun x => ⟨(y x.1 (skip_index j x.2), 0), Nat.succ_pos m⟩
  have hf : Function.Injective f := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ h
    have h1 : y b (skip_index j i) = y b' (skip_index j i') :=
      congrArg (fun v : RelationTerm fun _ : ι => m + 1 => v.1.1) h
    have h2 : ((b, skip_index j i) : Fin (N - 1) × Fin N) = (b', skip_index j i') := hy h1
    simp only [Prod.mk.injEq] at h2 ⊢
    exact ⟨h2.1, skip_index_injective j h2.2⟩
  have hd : Matrix.det (Matrix.of fun b i =>
      (exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b (skip_index j i))).coeff 0) =
      rename f (Matrix.det (Matrix.mvPolynomialX (Fin (N - 1)) (Fin (N - 1)) K)) := by
    rw [AlgHom.map_det]
    congr 1
    refine Matrix.ext fun b i => ?_
    rw [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply,
      rename_X, universal_polynomial_coeff_zero] <;> rfl
  rw [hd]
  exact fun h => Matrix.det_mvPolynomialX_ne_zero (Fin (N - 1)) K
    ((map_eq_zero_iff _ (rename_injective f hf)).1 h)

private theorem exists_witt_column_combination {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) {j₁ j : Fin N}
    (hj : j ≠ j₁) :
    ∃ c : Fin (N - 1) → WittVector p (Pol_101 K fun _ : ι => m + 1),
      (∀ b, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (c b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b i) =
        if i = j then witt_column p K m y j₁ else 0) ∧
      (∑ b, c b * exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        -(witt_column p K m y j).coeff 0 := by
  obtain ⟨j', hj'⟩ := exists_skip_index hj
  let A : Matrix (Fin (N - 1)) (Fin (N - 1)) (WittVector p (Pol_101 K fun _ : ι => m + 1)) :=
    Matrix.of fun b i => exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b (skip_index j₁ i))
  have stable_subspace_of_commuting_span : witt_column p K m y j₁ = (-1) ^ (j₁ : ℕ) * A.det := rfl
  have height_bihomogeneous_le : ∀ i, i ≠ j₁ →
      ∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b i) =
        if i = j then witt_column p K m y j₁ else 0 := by
    intro i hi
    obtain ⟨i', rfl⟩ := exists_skip_index hi
    have h := congrFun (congrFun (Matrix.adjugate_mul A) j') i'
    rw [Matrix.mul_apply] at h
    simp only [mul_assoc, ← Finset.mul_sum]
    change (-1) ^ (j₁ : ℕ) * ∑ b, A.adjugate j' b * A b i' = _
    rw [h, stable_subspace_of_commuting_span, Matrix.smul_apply, Matrix.one_apply, ← hj']
    by_cases e : i' = j'
    · subst e
      simp
    · rw [if_neg (Ne.symm e), if_neg fun h' => e (skip_index_injective j₁ h')]
      simp
  refine ⟨fun b => (-1) ^ (j₁ : ℕ) * A.adjugate j' b, fun b => ?_, height_bihomogeneous_le, ?_⟩
  · refine ((witt_coefficient_condition_neg_one_pow (j₁ : ℕ)).mul ?_).ideal_morphism_transport (zero_add _)
    rw [Matrix.adjugate_apply]
    refine (witt_coefficient_condition_det (γ := 1) _ fun r s => ?_).ideal_morphism_transport (by simp)
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer.mono (polynomial_filtration_monotone_2 p K m) zero_le_one
      · exact MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
    · exact witt_condition_universal_polynomial p K m _
  · have constraint_indicator_product : ∀ i, i ≠ j₁ → ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b i)).coeff 0 =
          if i = j then (witt_column p K m y j₁).coeff 0 else 0 := by
      intro i hi
      have h := congrArg WittVector.constantCoeff (height_bihomogeneous_le i hi)
      simp only [map_sum, map_mul, apply_ite WittVector.constantCoeff, map_zero] at h
      simp only [← WittVector.constantCoeff_apply, map_mul]
      exact h
    have hz :
        (∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
          (exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply, map_sum, map_mul]
    have key : ∑ i, (∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b i)).coeff 0) * (witt_column p K m y i).coeff 0 = 0 := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.mul_sum, row_dot_witt_column_zero p K m y j b, mul_zero]
    rw [Finset.sum_eq_add j₁ j hj.symm (fun i _ hi => by rw [constraint_indicator_product i hi.1, if_neg hi.2, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), ← hz,
      constraint_indicator_product j hj, if_pos rfl] at key
    have e : (witt_column p K m y j₁).coeff 0 *
        ((∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 +
          (witt_column p K m y j).coeff 0) = 0 := by
      rw [← key]
      ring
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h (witt_column_constant_ne_zero p K m y hy j₁)
    · exact eq_neg_of_add_eq_zero_left h
end ObservableFiltrationHypotheses

theorem prime_polynomial_finset_condition : polynomial_support_condition_15 := by
  intro p _ K _ _ ι _ _ N m y _ hy
  exact ⟨witt_condition_universal_polynomial p K m, witt_column_coeff_bound p K m y, column_minor_eq_witt_constant p K m y,
    fun _ _ hj => exists_witt_column_combination p K m y hy hj⟩

end ExplicitBounds_1.EffectiveSubspace_1
