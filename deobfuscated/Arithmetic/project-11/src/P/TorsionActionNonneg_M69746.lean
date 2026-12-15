import P.DegreeGrowthBound_M10391

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1 MvPolynomial

def matrix_substitution_1 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) F



private def binary_linear_substitution_2 (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℤ :=
  ![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1]

private def binary_substitution (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![C (a : ℚ) * X 0 + C (b : ℚ) * X 1, C (c : ℚ) * X 0 + C (e : ℚ) * X 1]

private def binary_linear_substitution_1 (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![(C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (e : ℚ) * X 0 - C (b : ℚ) * X 1),
    (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (a : ℚ) * X 1 - C (c : ℚ) * X 0)]

private theorem matrix_substitution_eq_aeval (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    matrix_substitution_1 a b c e F = aeval (binary_linear_substitution_2 a b c e) F := rfl

private theorem eval_aeval_eq_eval_comp_3 (g : Fin 2 → ℤ) (h : Fin 2 → MvPolynomial (Fin 2) ℤ)
    (P : MvPolynomial (Fin 2) ℤ) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem partial_specialization_matrix_substitution (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) :
    exists_partial_specialization_lift (matrix_substitution_1 a b c e F) x y = exists_partial_specialization_lift F (a * x + b * y) (c * x + e * y) := by
  unfold exists_partial_specialization_lift
  have wed_100 : (fun l => eval ![x, y] (binary_linear_substitution_2 a b c e l)) = ![a * x + b * y, c * x + e * y] := by
    funext i
    fin_cases i <;> simp [binary_linear_substitution_2]
  rw [matrix_substitution_eq_aeval, eval_aeval_eq_eval_comp_3, wed_100]

private theorem squarefree_map_of_inverse {R G : Type*} [CommRing R] [FunLike G R R] [RingHomClass G
    R R]
    (f g : G) (hfg : ∀ p, f (g p) = p) (hgf : ∀ p, g (f p) = p) {P : R} (hP : Squarefree P) :
    Squarefree (f P) := by
  unfold Squarefree at hP ⊢
  intro y hy
  have h1 : g y * g y ∣ P := by
    obtain ⟨z, hz⟩ := hy
    exact ⟨g z, by rw [← map_mul, ← map_mul, ← hz, hgf]⟩
  have h2 := (hP _ h1).map f
  rwa [hfg] at h2

private theorem map_matrix_substitution (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    map (Int.castRingHom ℚ) (matrix_substitution_1 a b c e F) = aeval (binary_substitution a b c e) (map (Int.castRingHom ℚ)
        F) := by
  have hvw : ∀ i, map (Int.castRingHom ℚ) (binary_linear_substitution_2 a b c e i) = binary_substitution a b c e i := by
    intro i
    fin_cases i <;> simp [binary_linear_substitution_2, binary_substitution]
  rw [matrix_substitution_eq_aeval]
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, map_X, hp, hvw]

theorem ridout_form_matrix_substitution {d : ℕ} {a b c e : ℤ} {F : MvPolynomial (Fin 2) ℤ}
    (dif_105 : a * e - b * c = 1 ∨ a * e - b * c = -1) (hF : ridout_form_condition d F) : ridout_form_condition d (matrix_substitution_1 a
        b c e F) := by
  refine ⟨?_, ?_⟩
  · have wed_100 : ∀ i, (binary_linear_substitution_2 a b c e i).IsHomogeneous 1 := by
      intro i
      fin_cases i
      · exact (isHomogeneous_C_mul_X a 0).add (isHomogeneous_C_mul_X b 1)
      · exact (isHomogeneous_C_mul_X c 0).add (isHomogeneous_C_mul_X e 1)
    have h := hF.1.eval₂ (algebraMap ℤ (MvPolynomial (Fin 2) ℤ)) (binary_linear_substitution_2 a b c e)
      (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C _ _) wed_100
    rw [one_mul] at h
    rw [matrix_substitution_eq_aeval, aeval_def]
    exact h
  · have hz : (a * e - b * c) ^ 2 = 1 := by
      rcases dif_105 with h | h <;> rw [h] <;> norm_num
    have hq : ((a : ℚ) * e - b * c) ^ 2 = 1 := by exact_mod_cast hz
    have hD : (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ) : MvPolynomial (Fin 2) ℚ) ^ 2 = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, ← map_pow, hq, map_one]
    have e1 : ∀ p, aeval (binary_substitution a b c e) (aeval (binary_linear_substitution_1 a b c e) p) = p := by
      have h : (aeval (binary_substitution a b c e)).comp (aeval (binary_linear_substitution_1 a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0 : aeval (binary_substitution a b c e) (aeval (binary_linear_substitution_1 a b c e) (X 0 : MvPolynomial (Fin 2) ℚ))
            = X 0 := by
          simp only [binary_substitution, binary_linear_substitution_1, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
        have h1 : aeval (binary_substitution a b c e) (aeval (binary_linear_substitution_1 a b c e) (X 1 : MvPolynomial (Fin 2) ℚ))
            = X 1 := by
          simp only [binary_substitution, binary_linear_substitution_1, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    have e2 : ∀ p, aeval (binary_linear_substitution_1 a b c e) (aeval (binary_substitution a b c e) p) = p := by
      have h : (aeval (binary_linear_substitution_1 a b c e)).comp (aeval (binary_substitution a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0 : aeval (binary_linear_substitution_1 a b c e) (aeval (binary_substitution a b c e) (X 0 : MvPolynomial (Fin 2) ℚ))
            = X 0 := by
          simp only [binary_substitution, binary_linear_substitution_1, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
        have h1 : aeval (binary_linear_substitution_1 a b c e) (aeval (binary_substitution a b c e) (X 1 : MvPolynomial (Fin 2) ℚ))
            = X 1 := by
          simp only [binary_substitution, binary_linear_substitution_1, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    rw [map_matrix_substitution]
    exact squarefree_map_of_inverse (aeval (binary_substitution a b c e)) (aeval (binary_linear_substitution_1 a b c e))
      e1 e2 hF.2

private theorem torsion_action_nonneg (p : MvPolynomial (Fin 2) ℤ) : 0 ≤ CompatibleTorsionAction p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem coeff_mass_eq_sum_of_support_subset {p : MvPolynomial (Fin 2) ℤ} {S : Finset (Fin 2 →₀ ℕ)}
    (h : p.support ⊆ S) : CompatibleTorsionAction p = ∑ m ∈ S, |(p.coeff m : ℝ)| := by
  unfold CompatibleTorsionAction
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff] at hm
  simp [hm]

private theorem binary_norm_add_le (p q : MvPolynomial (Fin 2) ℤ) : CompatibleTorsionAction (p + q) ≤ CompatibleTorsionAction p + CompatibleTorsionAction q := by
  rw [coeff_mass_eq_sum_of_support_subset (MvPolynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    coeff_mass_eq_sum_of_support_subset (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    coeff_mass_eq_sum_of_support_subset (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add, Int.cast_add]
  exact abs_add_le _ _

private theorem torsion_bound_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    CompatibleTorsionAction (∑ i ∈ s, f i) ≤ ∑ i ∈ s, CompatibleTorsionAction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CompatibleTorsionAction]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (binary_norm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem coeff_mass_monomial_le (s : Fin 2 →₀ ℕ) (c : ℤ) : CompatibleTorsionAction (monomial s c) ≤ |(c : ℝ)| := by
  rw [coeff_mass_eq_sum_of_support_subset MvPolynomial.support_monomial_subset]
  simp

private theorem torsion_bound_mul_le (p q : MvPolynomial (Fin 2) ℤ) : CompatibleTorsionAction (p * q) ≤ CompatibleTorsionAction p * CompatibleTorsionAction q := by
  have hpq : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) :=
      by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hpq]
  calc CompatibleTorsionAction (∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j))
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, CompatibleTorsionAction (monomial (i + j) (p.coeff i * q.coeff j)) :=
        (torsion_bound_sum_le _ _).trans (Finset.sum_le_sum fun i _ => torsion_bound_sum_le _ _)
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, |(p.coeff i : ℝ)| * |(q.coeff j : ℝ)| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine (coeff_mass_monomial_le _ _).trans (le_of_eq ?_)
        rw [Int.cast_mul, abs_mul]
    _ = CompatibleTorsionAction p * CompatibleTorsionAction q := by simp only [CompatibleTorsionAction, Finset.sum_mul_sum]

private theorem binary_norm_one_le : CompatibleTorsionAction (1 : MvPolynomial (Fin 2) ℤ) ≤ 1 := by
  have h : (1 : MvPolynomial (Fin 2) ℤ) = monomial 0 1 := by rw [← C_1, C_apply]
  rw [h]
  exact (coeff_mass_monomial_le _ _).trans (by simp)

private theorem binary_norm_pow_le (p : MvPolynomial (Fin 2) ℤ) (k : ℕ) : CompatibleTorsionAction (p ^ k) ≤ CompatibleTorsionAction p ^ k := by
  induction k with
  | zero => simpa using binary_norm_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (torsion_bound_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (torsion_action_nonneg _))

private theorem binary_norm_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    CompatibleTorsionAction (∏ i ∈ s, f i) ≤ ∏ i ∈ s, CompatibleTorsionAction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using binary_norm_one_le
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (torsion_bound_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (torsion_action_nonneg _))

private theorem binary_norm_const_mul_le (c : ℤ) (p : MvPolynomial (Fin 2) ℤ) : CompatibleTorsionAction (C c * p) ≤ |(c : ℝ)| * CompatibleTorsionAction p
    :=
  (torsion_bound_mul_le _ _).trans (mul_le_mul_of_nonneg_right (by rw [C_apply]; exact coeff_mass_monomial_le _ _)
      (torsion_action_nonneg _))

private theorem binary_norm_linear_le (a b : ℤ) :
    CompatibleTorsionAction (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) ℤ) ≤ |(a : ℝ)| + |(b : ℝ)| := by
  refine (binary_norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
  · rw [C_mul_X_eq_monomial]
    exact coeff_mass_monomial_le _ _

theorem matrix_substitution_size_le {d : ℕ} (a b c e : ℤ) {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    CompatibleTorsionAction (matrix_substitution_1 a b c e F) ≤ ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) ^ d * CompatibleTorsionAction F := by
  set M : ℝ := ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) with hM
  have wed_100 : ∀ i, CompatibleTorsionAction (binary_linear_substitution_2 a b c e i) ≤ M := by
    intro i
    fin_cases i
    · refine (binary_norm_linear_le a b).trans ?_
      rw [hM]
      push_cast
      exact le_max_left _ _
    · refine (binary_norm_linear_le c e).trans ?_
      rw [hM]
      push_cast
      exact le_max_right _ _
  have hsum : matrix_substitution_1 a b c e F =
      ∑ m ∈ F.support, aeval (binary_linear_substitution_2 a b c e) (monomial m (F.coeff m)) := by
    rw [matrix_substitution_eq_aeval]
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine (torsion_bound_sum_le _ _).trans ?_
  rw [CompatibleTorsionAction, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ m.support, m i = d := by
    have h := hF (MvPolynomial.mem_support_iff.mp hm)
    have h2 : Finsupp.degree m = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact h
    exact h2
  have height_bound_prod : CompatibleTorsionAction (m.prod fun i k => binary_linear_substitution_2 a b c e i ^ k) ≤ M ^ d := by
    rw [Finsupp.prod]
    refine (binary_norm_prod_le _ _).trans ?_
    refine (Finset.prod_le_prod₀ (fun i _ => torsion_action_nonneg _)
      (fun i _ => (binary_norm_pow_le _ _).trans (pow_le_pow_left₀ (torsion_action_nonneg _) (wed_100 i) _))).trans (le_of_eq
          ?_)
    rw [Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (binary_norm_const_mul_le _ _).trans ?_
  rw [mul_comm (M ^ d)]
  exact mul_le_mul_of_nonneg_left height_bound_prod (abs_nonneg _)

end ExplicitBounds_1.PolynomialGrowthBounds
