module
public import P.RelativeDegreeBound_M24373

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ArchimedeanEmbeddings

open AbcStatement_1 Real Module MvPolynomial

namespace field_compositum_condition_2

noncomputable def restrict_to_line (p : ℕ) [NeZero p] : MvPolynomial (Option (ZMod p)) ℤ :=
  ∑ t : ZMod p, C 6 * X (some t) ^ 2 - C (p : ℤ) * X none

variable {p : ℕ} [NeZero p]

theorem aeval_restrict_to_line (v : Option (ZMod p) → ℂ) :
    aeval v (restrict_to_line p) = ∑ t : ZMod p, 6 * v (some t) ^ 2 - p * v none := by
  simp [restrict_to_line]

theorem auxiliary_polynomial_coeff_formula (m : Option (ZMod p) →₀ ℕ) :
    (restrict_to_line p).coeff m = (∑ t : ZMod p, if Finsupp.single (some t) 2 = m then 6 else 0) -
      if Finsupp.single none 1 = m then (p : ℤ) else 0 := by
  classical
  rw [restrict_to_line, coeff_sub, coeff_sum, coeff_C_mul, coeff_X]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]

theorem total_degree_restrict_to_line_le : (restrict_to_line p).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X_pow]
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
    norm_num

theorem sum_abs_coeff_restrict_to_line :
    ∑ m ∈ (restrict_to_line p).support, |((restrict_to_line p).coeff m : ℝ)| = 7 * p := by
  classical
  set T : Finset (Option (ZMod p) →₀ ℕ) :=
    insert (Finsupp.single none 1) (Finset.univ.image fun t : ZMod p => Finsupp.single (some t) 2)
  have hsq : ∀ t s : ZMod p, Finsupp.single (some t) 2 = Finsupp.single (some s) 2 ↔ t = s := by
    intro t s
    constructor
    · intro h
      exact Option.some_injective _ (Finsupp.single_left_injective two_ne_zero h)
    · rintro rfl
      rfl
  have eva_108 : ∀ t : ZMod p, Finsupp.single (some t) 2 ≠ Finsupp.single (none : Option (ZMod p)) 1 := by
    intro t h
    have := congrArg (fun f : Option (ZMod p) →₀ ℕ => f none) h
    simp at this
  have hsub : (restrict_to_line p).support ⊆ T := by
    intro m hm
    by_contra hT
    apply (mem_support_iff.1 hm)
    simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hT
    rw [auxiliary_polynomial_coeff_formula, ite_eq_right (Ne.symm hT.1), Finset.sum_eq_zero fun t _ => ite_eq_right (hT.2 t)]
    simp
  rw [Finset.sum_subset hsub fun m _ hm => by rw [notMem_support_iff.1 hm]; simp]
  rw [Finset.sum_insert (by simpa using fun t => eva_108 t),
    Finset.sum_image fun t _ s _ h => (hsq t s).1 h]
  have h1 : (restrict_to_line p).coeff (Finsupp.single none 1) = -p := by
    rw [auxiliary_polynomial_coeff_formula, ite_eq_left rfl, Finset.sum_eq_zero fun t _ => ite_eq_right (eva_108 t)]
    simp
  have h2 : ∀ s : ZMod p, (restrict_to_line p).coeff (Finsupp.single (some s) 2) = 6 := by
    intro s
    rw [auxiliary_polynomial_coeff_formula, ite_eq_right (eva_108 s).symm]
    simp [hsq]
  simp only [h1, h2]
  simp
  ring

end field_compositum_condition_2

open field_compositum_condition_2 in
theorem field_compositum_condition_1 : field_compositum_condition_2 := by
  intro hL p _ L _ j Λ ν h γ hp h_loc_10644 h_loc_19729 hγ h_ne_zero_669
  obtain ⟨-, -, hlv⟩ := hL p L j Λ (residue_matrix_fiber ν) _ hp h_loc_10644 h_loc_19729 rfl
  set v : Option (ZMod p) → ℂ := fun i =>
    i.elim (Λ.g₂ / 2) fun t => Λ.weierstrassP (torsion_period_value Λ h (t • ν)) with wed_100
  have com_102 : ∀ i, v i = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
      v i = Λ.weierstrassP (torsion_period_value Λ h a) ∨ v i = Λ.derivWeierstrassP (torsion_period_value Λ h a) := by
    rintro (_ | t)
    · exact Or.inl rfl
    · exact Or.inr ⟨h, t • ν, Or.inl rfl⟩
  have heval : ((γ : Algebraic_1) : ℂ) = aeval v (restrict_to_line p) := by
    rw [hγ, aeval_restrict_to_line, Finset.sum_sub_distrib]
    simp [wed_100, Finset.card_univ, ZMod.card]
  have key := hlv _ (restrict_to_line p) v γ com_102 heval h_ne_zero_669
  rw [sum_abs_coeff_restrict_to_line] at key
  refine le_trans ?_ key
  have exists_weighted_homogeneous_monic_relation : ((restrict_to_line p).totalDegree : ℝ) ≤ 2 := by exact_mod_cast total_degree_restrict_to_line_le
  have h_loc_19600 : 0 ≤ ht j := by
    unfold ht
    positivity
  have hl : 0 ≤ eval_weighted_homogeneous_scale (finrank ℚ L) (ht j) p := by
    unfold eval_weighted_homogeneous_scale
    have : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    positivity
  nlinarith

end Corollaries_1.zilber_pink_conjecture_1.ArchimedeanEmbeddings
