module
public import P.DimensionBound_M66456

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

section number_field_zeta_condition
variable {F : Type} [Field F] [NumberField F]

private lemma ht_nonneg (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma ht_zero : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma height_mul_le_add (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hF.le

private lemma ht_add_le_add_log_two (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have exists_ring_maps_with_nilpotent_images : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [exists_ring_maps_with_nilpotent_images] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma hei_108 {ι : Type*} (s : Finset ι) (f : ι → F) (c : ℝ)
    (hf : ∀ x ∈ s, ht (f x) ≤ c) : ht (∑ x ∈ s, f x) ≤ s.card * (c + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ht_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have := ht_add_le_add_log_two (f a) (∑ x ∈ s, f x)
    push_cast
    linarith

private lemma coeff_mul_height_le {n : ℕ} {h h' : ℝ} (p q : F[X]) (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) (hph : ∀ j, ht (p.coeff j) ≤ h) (h_le_3097 : ∀ j, ht (q.coeff j) ≤ h')
    (j : ℕ) : ht ((p * q).coeff j) ≤ (2 * n + 1) * (h + h' + 1) := by
  have h0 : 0 ≤ h := (ht_nonneg _).trans (hph 0)
  have h_loc_23187 : 0 ≤ h' := (ht_nonneg _).trans (h_le_3097 0)
  by_cases hj : j ≤ 2 * n
  · rw [coeff_mul]
    have hs := hei_108 (Finset.HasAntidiagonal.antidiagonal j)
      (fun x => p.coeff x.1 * q.coeff x.2) (h + h')
      fun x _ => (height_mul_le_add _ _).trans (add_le_add (hph _) (h_le_3097 _))
    rw [Finset.Nat.card_antidiagonal] at hs
    refine hs.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    exact_mod_cast Nat.succ_le_succ hj
  · have exists_weighted_homogeneous_monic_relation : (p * q).natDegree < j :=
      (natDegree_mul_le.trans (by omega)).trans_lt (by omega : 2 * n < j)
    rw [coeff_eq_zero_of_natDegree_lt exists_weighted_homogeneous_monic_relation, ht_zero]
    positivity

end number_field_zeta_condition

private lemma two_mul_le_dimension_bound (g : ℕ) : 2 * g ≤ dimension_bound_1 g := by
  unfold dimension_bound_1
  have h1 : 1 ≤ 4 * (g + 1) := by omega
  calc 2 * g ≤ 4 * (g + 1) := by omega
    _ = (4 * (g + 1)) ^ 1 := (pow_one _).symm
    _ ≤ (4 * (g + 1)) ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)

private lemma height_le_dimension_bound_mul (g : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    2 * ((2 * g + 1 : ℝ) * ((2 * g + 1) * (H + H + 1) + 1)) ≤ dimension_bound_1 g * (1 + H) := by
  unfold dimension_bound_1
  push_cast
  have hk : (1 : ℝ) ≤ g + 1 := by
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    linarith
  set k : ℝ := g + 1 with h_arg_1200
  have e : (2 * g + 1 : ℝ) = 2 * k - 1 := by rw [h_arg_1200]; ring
  rw [e, show (4 * ((g : ℝ) + 1)) = 4 * k by rw [h_arg_1200]]
  have valuation_condition_of_analytic_hypotheses : k ≤ k ^ 2 := by nlinarith
  have h_le_8537 : k ^ 2 ≤ k ^ 4 := by nlinarith
  have hle_101 : 0 ≤ 1 + H := by linarith
  have step : 2 * ((2 * k - 1) * ((2 * k - 1) * (H + H + 1) + 1)) ≤ 20 * k ^ 2 * (1 + H) := by
    nlinarith
  calc 2 * ((2 * k - 1) * ((2 * k - 1) * (H + H + 1) + 1)) ≤ 20 * k ^ 2 * (1 + H) := step
    _ ≤ 256 * k ^ 4 * (1 + H) := by nlinarith
    _ = (4 * k) ^ 4 * (1 + H) := by ring

private lemma degree_le_mono {F : Type} [Field F] {A : F[X][X]} {m n : ℕ} (h : DegreeLe_1 A m)
    (hmn : m ≤ n) :
    DegreeLe_1 A n :=
  ⟨h.1.trans hmn, fun i => (h.2 i).trans hmn⟩

theorem number_field_dimension_estimate : submodule_limit_add_mul_bounds := by
  intro F K _ _ _ _ t y g H a b ha hb
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, hab⟩ := ha
  obtain ⟨A', B', hB', hA', h_loc_23278, h_arg_3504, h_arg_13257, h_ne_zero_1195⟩ := hb
  simp only [AlgHom.toRingHom_eq_coe] at hab h_ne_zero_1195 ⊢
  have hH : 0 ≤ H := (ht_nonneg _).trans (h_ne_zero_85 0)
  have h2g := two_mul_le_dimension_bound g
  have hbound := height_le_dimension_bound_mul g hH
  set E : ℝ := (2 * g + 1 : ℝ) * (H + H + 1) with h_loc_18443
  have h_loc_1940 : 0 ≤ E := by positivity
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hg1 : (1 : ℝ) ≤ 2 * g + 1 := by
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    linarith
  have h_loc_18716 : E + 1 ≤ (2 * g + 1 : ℝ) * (E + 1) := by nlinarith
  have hcoeff : ∀ (p q : F[X]), p.natDegree ≤ g → q.natDegree ≤ g → (∀ j, ht (p.coeff j) ≤ H) →
      (∀ j, ht (q.coeff j) ≤ H) → ∀ j, ht ((p * q).coeff j) ≤ E :=
    fun p q hp hq hph h_le_3097 j => coeff_mul_height_le p q hp hq hph h_le_3097 j
  have hden : ∀ j, ht ((B * B').coeff j) ≤ dimension_bound_1 g * (1 + H) := fun j =>
    (hcoeff B B' h_le_2249 h_loc_23278 h_ne_zero_85 h_arg_13257 j).trans (by linarith)
  have h_loc_9944 : (B * B').natDegree ≤ dimension_bound_1 g := natDegree_mul_le.trans (by omega)
  constructor
  · refine ⟨A * C B' + A' * C B, B * B', mul_ne_zero hB hB', ?_, h_loc_9944, ?_, hden, ?_⟩
    · refine degree_le_mono ⟨?_, fun i => ?_⟩ h2g
      · exact natDegree_add_le_of_degree_le
          ((natDegree_mul_C_le _ _).trans (by have := hA.1; omega))
          ((natDegree_mul_C_le _ _).trans (by have := hA'.1; omega))
      · rw [coeff_add, coeff_mul_C, coeff_mul_C]
        exact natDegree_add_le_of_degree_le
          (natDegree_mul_le.trans (by have := hA.2 i; omega))
          (natDegree_mul_le.trans (by have := hA'.2 i; omega))
    · intro i j
      rw [coeff_add, coeff_mul_C, coeff_mul_C, coeff_add]
      have h1 := hcoeff _ _ (hA.2 i) h_loc_23278 (h_loc_8034 i) h_arg_13257 j
      have h2 := hcoeff _ _ (hA'.2 i) h_le_2249 (h_arg_3504 i) h_ne_zero_85 j
      have := ht_add_le_add_log_two ((A.coeff i * B').coeff j) ((A'.coeff i * B).coeff j)
      nlinarith
    · rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, map_mul]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      linear_combination (aeval t B') * hab + (aeval t B) * h_ne_zero_1195
  · refine ⟨A * A', B * B', mul_ne_zero hB hB', ?_, h_loc_9944, ?_, hden, ?_⟩
    · refine degree_le_mono ⟨natDegree_mul_le.trans (by have := hA.1; have := hA'.1; omega),
        fun i => ?_⟩ h2g
      rw [coeff_mul]
      exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
        natDegree_mul_le.trans (by have := hA.2 x.1; have := hA'.2 x.2; omega)
    · intro i j
      by_cases hi : i ≤ 2 * g
      · rw [coeff_mul, finsetSum_coeff]
        have hs := hei_108 (Finset.HasAntidiagonal.antidiagonal i)
          (fun x => (A.coeff x.1 * A'.coeff x.2).coeff j) E
          fun x _ => hcoeff _ _ (hA.2 x.1) (hA'.2 x.2) (h_loc_8034 x.1) (h_arg_3504 x.2) j
        rw [Finset.Nat.card_antidiagonal] at hs
        have hi' : ((i + 1 : ℕ) : ℝ) ≤ 2 * g + 1 := by exact_mod_cast Nat.succ_le_succ hi
        refine hs.trans ((mul_le_mul_of_nonneg_right hi' (by linarith)).trans ?_)
        linarith
      · have exists_weighted_homogeneous_monic_relation : (A * A').natDegree < i :=
          (natDegree_mul_le.trans (by have := hA.1; have := hA'.1; omega)).trans_lt
            (by omega : 2 * g < i)
        rw [coeff_eq_zero_of_natDegree_lt exists_weighted_homogeneous_monic_relation, coeff_zero, ht_zero]
        positivity
    · rw [eval₂_mul, map_mul]
      simp only [AlgHom.toRingHom_eq_coe]
      linear_combination (aeval t B' * b) * hab +
        (A.eval₂ ((aeval t : F[X] →ₐ[F] K) : F[X] →+* K) y) * h_ne_zero_1195

end Corollaries_1.Curves_1
