module
public import P.PolynomialExpressionBoundMapOfMonomial_M56476
public import P.WittVanishingMono_M52316
public import P.ExistsBoundedLocalIdealExpansion_M41491
public import P.ExistsBoundedCounterexampleCondition_M58526
public import P.TotalDegreePderivLeOfLeSucc_M26718

@[expose] public section

noncomputable section

namespace w_arith.V.CoprimeSumHypotheses.MultivariatePolynomials

open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.polynomial_degree_condition_3
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (witt_vector_mv_polynomial_eval)

section h_arg_4004

variable {σ F : Type} [CommRing F]

def weighted_coefficient_subgroup (G : ℤ → AddSubgroup F) (w : σ → ℕ) (lam : ℕ) (x : ℤ) :
    AddSubgroup (MvPolynomial σ F) where
  carrier := {Q | ∀ b, Q.coeff b ∈ G (x - lam * (Finsupp.weight w b : ℤ))}
  zero_mem' := by intro b; simp
  add_mem' := by intro Q₁ Q₂ h₁ h₂ b; simpa using add_mem (h₁ b) (h₂ b)
  neg_mem' := by intro Q h b; simpa using neg_mem (h b)

def ring_filtration_of_submodules (G : Mri_100 F) (w : σ → ℕ) (lam : ℕ) : Mri_100 (MvPolynomial σ F) where
  F := weighted_coefficient_subgroup G.F w lam
  one := by
    classical
    intro b
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using G.one
    · exact zero_mem _
  mul := by
    classical
    intro x y a c ha hc b
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    have e : x + y - (lam : ℤ) * (Finsupp.weight w b : ℤ) =
        (x - lam * (Finsupp.weight w q.1 : ℤ)) + (y - lam * (Finsupp.weight w q.2 : ℤ)) := by
      rw [← hq', map_add]; push_cast; ring
    rw [e]
    exact G.mul (ha q.1) (hc q.2)

theorem weighted_filtration_monotone_1 {G : Mri_100 F} (hG : Monotone G.F) (w : σ → ℕ) (lam : ℕ) :
    Monotone (ring_filtration_of_submodules G w lam).F := by
  intro x y hxy Q hQ b
  exact hG (by linarith) (hQ b)

theorem constant_mem_filtration {G : Mri_100 F} (w : σ → ℕ) (lam : ℕ) {x : ℤ} {r : F} (hr : r ∈ G.F x) :
    C r ∈ (ring_filtration_of_submodules G w lam).F x := by
  classical
  intro b
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hr
  · exact zero_mem _

theorem variable_mem_weight_filtration_of_add_eq_zero (G : Mri_100 F) (w : σ → ℕ) (lam : ℕ) (v : σ) :
    X v ∈ (ring_filtration_of_submodules G w lam).F (lam * w v) := by
  classical
  intro b
  rw [coeff_X]
  split_ifs with h
  · subst h
    have hw : Finsupp.weight w (Finsupp.single v 1) = w v := by
      simp [Finsupp.weight_apply, Finsupp.sum_single_index]
    rw [hw, sub_self]
    exact G.one
  · exact zero_mem _

def graded_piece (F : Type) [CommRing F] : Mri_100 F where
  F x :=
    { carrier := {r | x < 0 → r = 0}
      zero_mem' := fun _ => rfl
      add_mem' := by intro a b h₁ h₂ hx; rw [h₁ hx, h₂ hx, add_zero]
      neg_mem' := by intro a h hx; rw [h hx, neg_zero] }
  one := by intro h; exact absurd h (lt_irrefl 0)
  mul := by
    intro x y a b ha hb hxy
    by_cases hx : x < 0
    · rw [ha hx, zero_mul]
    · rw [hb (by omega), mul_zero]

theorem monotone_graded_piece (F : Type) [CommRing F] : Monotone (graded_piece F).F := by
  intro x y hxy r hr hy
  exact hr (by omega)

variable {R : Type} [CommRing R] {L : Type} [Field L] [Algebra R L]

def parameter_filtration (d : R) : Mri_100 L where
  F x :=
    { carrier := {r | (x < 0 → r = 0) ∧ ∃ a : R, r * algebraMap R L d ^ x.toNat = algebraMap R L a}
      zero_mem' := ⟨fun _ => rfl, 0, by simp⟩
      add_mem' := by
        rintro r₁ r₂ ⟨h₁, a₁, e₁⟩ ⟨h₂, a₂, e₂⟩
        exact ⟨fun hx => by rw [h₁ hx, h₂ hx, add_zero], a₁ + a₂, by rw [add_mul, e₁, e₂, map_add]⟩
      neg_mem' := by
        rintro r ⟨h, a, e⟩
        exact ⟨fun hx => by rw [h hx, neg_zero], -a, by rw [neg_mul, e, map_neg]⟩ }
  one := ⟨fun h => absurd h (lt_irrefl 0), 1, by simp⟩
  mul := by
    rintro x y r₁ r₂ ⟨h₁, a₁, e₁⟩ ⟨h₂, a₂, e₂⟩
    by_cases hx : x < 0
    · have h0 : r₁ * r₂ = 0 := by rw [h₁ hx, zero_mul]
      exact ⟨fun _ => h0, 0, by rw [h0, zero_mul, map_zero]⟩
    by_cases hy : y < 0
    · have h0 : r₁ * r₂ = 0 := by rw [h₂ hy, mul_zero]
      exact ⟨fun _ => h0, 0, by rw [h0, zero_mul, map_zero]⟩
    refine ⟨fun h => absurd h (by omega), a₁ * a₂, ?_⟩
    rw [show (x + y).toNat = x.toNat + y.toNat by omega, pow_add, map_mul, ← e₁, ← e₂]
    ring

theorem monotone_degree_bound (d : R) : Monotone (parameter_filtration (L := L) d).F := by
  rintro x y hxy r ⟨h, a, e⟩
  refine ⟨fun hy => h (by omega), ?_⟩
  by_cases hx : x < 0
  · exact ⟨0, by rw [h hx]; simp⟩
  · refine ⟨a * d ^ (y.toNat - x.toNat), ?_⟩
    rw [map_mul, ← e, map_pow, mul_assoc, ← pow_add]
    congr 2
    omega

end h_arg_4004

section Degree

variable {ι K : Type} [Field K] {L : Type} [Field L] [Algebra (MvPolynomial ι K) L]
  [IsFractionRing (MvPolynomial ι K) L]

theorem total_degree_pow {d : MvPolynomial ι K} (hd : d ≠ 0) (k : ℕ) :
    (d ^ k).totalDegree = k * d.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero k hd) hd, ih]
    ring

theorem algebra_map_rat_func_ne_zero {d : MvPolynomial ι K} (hd : d ≠ 0) :
    algebraMap _ L d ≠ 0 := fun h =>
  hd (IsFractionRing.injective (MvPolynomial ι K) L (by rw [h, map_zero]))

def witt_coefficient_filtration (d : MvPolynomial ι K) (hd : d ≠ 0) : Mri_100 L where
  F x :=
    { carrier := {r | ∃ (e : ℕ) (a : MvPolynomial ι K),
        r * algebraMap _ L d ^ e = algebraMap _ L a ∧
        ((a.totalDegree : ℤ) ≤ x + e * d.totalDegree ∨ a = 0)}
      zero_mem' := ⟨0, 0, by simp, Or.inr rfl⟩
      add_mem' := by
        rintro r₁ r₂ ⟨e₁, a₁, h₁, k₁⟩ ⟨e₂, a₂, h₂, k₂⟩
        by_cases hr₁ : r₁ = 0
        · rw [hr₁, zero_add]; exact ⟨e₂, a₂, h₂, k₂⟩
        by_cases hr₂ : r₂ = 0
        · rw [hr₂, add_zero]; exact ⟨e₁, a₁, h₁, k₁⟩
        have hD := algebra_map_rat_func_ne_zero (L := L) hd
        have ha₁ : a₁ ≠ 0 := by
          rintro rfl
          rw [map_zero] at h₁
          exact hr₁ ((mul_eq_zero.1 h₁).resolve_right (pow_ne_zero _ hD))
        have ha₂ : a₂ ≠ 0 := by
          rintro rfl
          rw [map_zero] at h₂
          exact hr₂ ((mul_eq_zero.1 h₂).resolve_right (pow_ne_zero _ hD))
        have k₁' := k₁.resolve_right ha₁
        have k₂' := k₂.resolve_right ha₂
        refine ⟨e₁ + e₂, a₁ * d ^ e₂ + a₂ * d ^ e₁, ?_, Or.inl ?_⟩
        · rw [map_add, map_mul, map_mul, ← h₁, ← h₂, map_pow, map_pow, pow_add]
          ring
        · have m₁ : ((a₁ * d ^ e₂).totalDegree : ℤ) ≤ x + (e₁ + e₂ : ℕ) * d.totalDegree := by
            have := (totalDegree_mul a₁ (d ^ e₂)).trans
              (Nat.add_le_add_left (totalDegree_pow d e₂) _)
            zify at this
            push_cast
            linarith
          have m₂ : ((a₂ * d ^ e₁).totalDegree : ℤ) ≤ x + (e₁ + e₂ : ℕ) * d.totalDegree := by
            have := (totalDegree_mul a₂ (d ^ e₁)).trans
              (Nat.add_le_add_left (totalDegree_pow d e₁) _)
            zify at this
            push_cast
            linarith
          have log_height_add_le_of_finrank_le := totalDegree_add (a₁ * d ^ e₂) (a₂ * d ^ e₁)
          zify at log_height_add_le_of_finrank_le
          exact log_height_add_le_of_finrank_le.trans (max_le m₁ m₂)
      neg_mem' := by
        rintro r ⟨e, a, h, k⟩
        refine ⟨e, -a, by rw [neg_mul, h, map_neg], ?_⟩
        rcases k with k | k
        · left; rwa [totalDegree_neg]
        · right; rw [k, neg_zero] }
  one := ⟨0, 1, by simp, Or.inl (by simp)⟩
  mul := by
    rintro x y r₁ r₂ ⟨e₁, a₁, h₁, k₁⟩ ⟨e₂, a₂, h₂, k₂⟩
    refine ⟨e₁ + e₂, a₁ * a₂, by rw [map_mul, ← h₁, ← h₂, pow_add]; ring, ?_⟩
    rcases k₁ with k₁ | k₁
    · rcases k₂ with k₂ | k₂
      · left
        have := totalDegree_mul a₁ a₂
        zify at this
        push_cast
        linarith
      · right; rw [k₂, mul_zero]
    · right; rw [k₁, zero_mul]

theorem polynomial_filtration_monotone_2 (d : MvPolynomial ι K) (hd : d ≠ 0) : Monotone (witt_coefficient_filtration (L := L) d hd).F := by
  rintro x y hxy r ⟨e, a, h, k⟩
  exact ⟨e, a, h, k.imp_left fun k => by linarith⟩

theorem filtration_bound_of_clear_denominators (d : MvPolynomial ι K) (hd : d ≠ 0) {n : ℤ} {r : L}
    (hr : r ∈ (witt_coefficient_filtration d hd).F n) {E : ℕ} {a : MvPolynomial ι K}
    (ha : r * algebraMap _ L d ^ E = algebraMap _ L a) :
    (a.totalDegree : ℤ) ≤ n + E * d.totalDegree ∨ a = 0 := by
  obtain ⟨e, a', h', k'⟩ := hr
  have inj := IsFractionRing.injective (MvPolynomial ι K) L
  rcases le_or_gt e E with heE | h_loc_18923
  · have hq : a = a' * d ^ (E - e) := by
      apply inj
      rw [map_mul, ← h', ← ha, map_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' heE]
    rcases k' with k' | k'
    · left
      have := (totalDegree_mul a' (d ^ (E - e))).trans (Nat.add_le_add_left (totalDegree_pow d _) _)
      rw [← hq] at this
      zify [heE] at this
      nlinarith
    · right; rw [hq, k', zero_mul]
  · have hq : a' = a * d ^ (e - E) := by
      apply inj
      rw [map_mul, ← h', ← ha, map_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' h_loc_18923.le]
    by_cases ha0 : a = 0
    · exact Or.inr ha0
    have ha' : a' ≠ 0 := by rw [hq]; exact mul_ne_zero ha0 (pow_ne_zero _ hd)
    have k := k'.resolve_right ha'
    have exists_weighted_homogeneous_monic_relation : a'.totalDegree = a.totalDegree + (e - E) * d.totalDegree := by
      rw [hq, totalDegree_mul_of_isDomain ha0 (pow_ne_zero _ hd), total_degree_pow hd]
    rw [exists_weighted_homogeneous_monic_relation] at k
    zify [h_loc_18923.le] at k
    left
    nlinarith

theorem total_degree_det_le_card_mul_2 {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial ι K)) (c : Fin n → ℕ)
    (hM : ∀ r l, (M r l).totalDegree ≤ c r) : M.det.totalDegree ≤ ∑ r, c r := by
  classical
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun τ _ => ?_)
  have height_bound_prod : (∏ i, M (τ i) i).totalDegree ≤ ∑ r, c r := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (τ i) i).totalDegree ≤ ∑ i, c (τ i) := Finset.sum_le_sum fun i _ => hM _ _
      _ = ∑ r, c r := Equiv.sum_comp τ c
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
  · rw [h, one_smul]; exact height_bound_prod
  · rw [h, Units.neg_smul, one_smul, totalDegree_neg]; exact height_bound_prod

theorem total_degree_adjugate_le {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial ι K))
    (hM : ∀ r l, (M r l).totalDegree ≤ g) (i l : Fin n) :
    (M.adjugate i l).totalDegree ≤ (n - 1) * g := by
  classical
  rw [Matrix.adjugate_apply]
  have height_bihomogeneous_le : ∀ r l', ((M.updateRow l (Pi.single i 1)) r l').totalDegree ≤
      if r = l then 0 else g := by
    intro r l'
    by_cases hr : r = l
    · subst hr
      simp only [Matrix.updateRow_self, ↓reduceIte, Pi.single_apply]
      split_ifs
      · rw [totalDegree_one]
      · rw [totalDegree_zero]
    · simp only [Matrix.updateRow_ne hr, hr, ↓reduceIte]
      exact hM r l'
  refine (total_degree_det_le_card_mul_2 _ _ height_bihomogeneous_le).trans (le_of_eq ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [Finset.filter_ne' Finset.univ l, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

end Degree

end w_arith.V.CoprimeSumHypotheses.MultivariatePolynomials
