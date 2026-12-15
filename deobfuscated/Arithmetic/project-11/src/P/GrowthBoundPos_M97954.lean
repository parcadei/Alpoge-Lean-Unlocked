import P.NumberFieldPolynomialProperty_M65210
import P.MemIffSupportWeightLe_M28137

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.FinitePolynomialData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

variable [Pol_100]

section lists

private theorem sum_filter_eq_sum_ite_1 {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem sum_filtered_list_eq_finset_sum {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [sum_filter_eq_sum_ite_1, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem prime_family_index_le (hn : 0 < n) (l : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s) : ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s l
    ≤ n := by
  rcases l with m | c | automorphy_factor_pow_ne_zero_and_continuous | wei_130 | u <;> simp [ArithmeticGrowth.finite_ball_iteration_bound] <;> omega

theorem inr_inr_inl_mem_level_indices (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s) ∈ (ArithmeticGrowth.level_indices κ i : Finset
        (ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s)) := by
  simp [ArithmeticGrowth.level_indices]

theorem level_indices_mono {i j : Fin s} (h : j ≤ i) : (ArithmeticGrowth.level_indices κ j : Finset (ArithmeticGrowth.PrimeFamilyCompatibility ι
    κ φ s)) ⊆ ArithmeticGrowth.level_indices κ i := by
  intro l hl
  rcases l with m | c | automorphy_factor_pow_ne_zero_and_continuous | ⟨j', m⟩ | u <;> simp [ArithmeticGrowth.level_indices] at hl ⊢
  exact hl.trans h

theorem base_indices_subset_level_indices (i : Fin s) : (ArithmeticGrowth.compatible_prime_families κ : Finset (ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s)) ⊆
    ArithmeticGrowth.level_indices κ i := by
  intro l hl
  rcases l with m | c | automorphy_factor_pow_ne_zero_and_continuous | ⟨j', m⟩ | u
      <;> simp [ArithmeticGrowth.level_indices, ArithmeticGrowth.compatible_prime_families] at hl ⊢

def level_polynomial_substitution {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) :
    ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

private def eval_auxiliary_family (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0

theorem eval_level_substitution {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s) :
    eval (fun a => w (e.symm a)) (level_polynomial_substitution e ρ u i l) = eval_auxiliary_family ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [level_polynomial_substitution, eval_auxiliary_family] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

theorem pointed_substitution_fin (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k + 1)) (l : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s) :
    ArithmeticGrowth.pointed_extension_substitution (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = eval_auxiliary_family ρ u i
        (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [integer_constraint_entry, eval_auxiliary_family]; split_ifs <;> rfl)

theorem auxiliary_eval_congruent_substitution (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s) :
    eval_auxiliary_family ρ u i z l ≡ ArithmeticGrowth.pointed_extension_substitution (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^
            n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [eval_auxiliary_family, ArithmeticGrowth.pointed_extension_substitution]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _

theorem pointed_substitution_of_le (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s) (hl : l ∈ (ArithmeticGrowth.level_indices κ j :
        Finset (ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s))) :
    ArithmeticGrowth.pointed_extension_substitution (s := s) (k := k) n z ρ u (.inr (.inl j)) l = ArithmeticGrowth.pointed_extension_substitution (s := s)
        (k := k) n z ρ u (.inr
        (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [ArithmeticGrowth.level_indices] at hl; simp [ArithmeticGrowth.pointed_extension_substitution, hl, hl.trans h])

theorem pointed_substitution_apply (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s) (hl : l ∈ (ArithmeticGrowth.compatible_prime_families κ : Finset
        (ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s))) :
    ArithmeticGrowth.pointed_extension_substitution (s := s) (k := k) n z ρ u (.inl ()) l = ArithmeticGrowth.pointed_extension_substitution (s := s) (k :=
        k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [ArithmeticGrowth.compatible_prime_families] at hl <;> rfl

theorem pointed_extension_preserves_relation (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : ArithmeticGrowth.FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k) → ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s → ℤ} (hy :
        ArithmeticGrowth.integer_array_compatible p n y' (ArithmeticGrowth.pointed_extension_substitution (s := s) (k := k) n z ρ u))
    {v w : ArithmeticGrowth.FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k)} {l : ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s}
    (h : ArithmeticGrowth.pointed_extension_substitution (s := s) (k := k) n z ρ u v l = ArithmeticGrowth.pointed_extension_substitution (s := s) (k := k)
        n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (prime_family_index_le hn l))

end spec

section degree_constant_bounds_1

private theorem growth_bound_pos {k : ℕ} (hk : 1 ≤ k) : 0 < ArithmeticGrowth.degree_constant_3 k := by
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  unfold ArithmeticGrowth.degree_constant_3
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos matrix_comparison_of_local_data 2))

private theorem degree_constant_div_sq_le_one {k : ℕ} (hk : 1 ≤ k) : ArithmeticGrowth.degree_constant_3 k / (k : ℝ) ^ 2 ≤ 1 := by
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ val_151
  rw [div_le_one (by linarith)]
  unfold ArithmeticGrowth.degree_constant_3
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem polynomial_weight_one_le {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : ArithmeticGrowth.polynomial_weight_1 k s 1 ≤
    ArithmeticGrowth.polynomial_weight_1 k s j := by
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  unfold ArithmeticGrowth.polynomial_weight_1
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold ArithmeticGrowth.poly_growth_constant; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (growth_bound_pos hk).le (sq_nonneg _)) (degree_constant_div_sq_le_one hk) (by omega)

end degree_constant_bounds_1

end ExplicitBounds_1.FinitePolynomialData
