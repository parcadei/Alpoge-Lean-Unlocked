module
public import P.FiniteIndexData_M81242

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial

namespace integral_absolute_value_bound

theorem absolute_value_of_natural_bounded {F : Type} [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) : w n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc w ((n : F) + 1) ≤ w n + w 1 := w.add_le _ _
      _ ≤ n + 1 := by rw [w.map_one]; linarith

theorem abs_int_cast_le {F : Type} [Field F] (w : AbsoluteValue F ℝ) (k : ℤ) : w k ≤ k.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using absolute_value_of_natural_bounded w n
  · simpa [w.map_neg] using absolute_value_of_natural_bounded w n

theorem valuation_aeval_bound_2 {F μ : Type} [Field F] (w : AbsoluteValue F ℝ) (v : μ → F) (wed_100 : ∀ m, w (v m) ≤ 1)
    (q : MvPolynomial μ ℤ) : w (aeval v q) ≤ exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height q := by
  rw [aeval_def, eval₂_eq, exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height, Nat.cast_sum]
  refine (w.sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [w.map_mul, w.map_prod]
  have h1 : ∏ i ∈ s.support, w (v i ^ s i) ≤ 1 := by
    apply Finset.prod_le_one₀
    all_goals intro i _
    all_goals first
      | exact w.nonneg _
      | (rw [w.map_pow]; exact pow_le_one₀ (w.nonneg _) (wed_100 i))
  have h2 : w (algebraMap ℤ F (q.coeff s)) ≤ (q.coeff s).natAbs := by
    rw [algebraMap_int_eq, eq_intCast]; exact abs_int_cast_le w _
  calc _ ≤ ((q.coeff s).natAbs : ℝ) * 1 :=
        mul_le_mul h2 h1 (Finset.prod_nonneg fun _ _ => w.nonneg _) (Nat.cast_nonneg _)
    _ = _ := mul_one _

theorem weighted_root_estimate {F : Type} [Field F] (w : AbsoluteValue F ℝ) (p : Polynomial F) (hp : p ≠ 0) {β : F}
    (hβ : p.eval β = 0) :
    w β ≤ max 1 ((∑ i ∈ Finset.range p.natDegree, w (p.coeff i)) / w p.leadingCoeff) := by
  rcases le_or_gt (w β) 1 with h | h
  · exact le_max_of_le_left h
  refine le_max_of_le_right ?_
  have hlc : 0 < w p.leadingCoeff := w.pos (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hsum : p.leadingCoeff * β ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i * β ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at hβ
    rw [Polynomial.leadingCoeff]
    linear_combination hβ
  have key : w p.leadingCoeff * w β ^ p.natDegree ≤
      (∑ i ∈ Finset.range p.natDegree, w (p.coeff i)) * w β ^ (p.natDegree - 1) := by
    calc w p.leadingCoeff * w β ^ p.natDegree = w (∑ i ∈ Finset.range p.natDegree, p.coeff i * β ^ i) := by
          rw [← w.map_pow, ← w.map_mul, hsum, w.map_neg]
      _ ≤ ∑ i ∈ Finset.range p.natDegree, w (p.coeff i) * w β ^ (p.natDegree - 1) := by
        refine (w.sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [w.map_mul, w.map_pow]
        have := Finset.mem_range.mp hi
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.le (by omega)) (w.nonneg _)
      _ = _ := (Finset.sum_mul ..).symm
  rw [le_div_iff₀ hlc]
  cases hn : p.natDegree with
  | zero =>
    rw [hn] at key
    simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, zero_mul] at key
    linarith
  | succ k =>
    rw [hn, Nat.add_sub_cancel, pow_succ] at key
    have ht : 0 < w β ^ k := pow_pos (by linarith) _
    refine le_of_mul_le_mul_right ?_ ht
    nlinarith [key]

theorem polynomial_eval_mem_and_residue {K F μ : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (y : μ → K) (hy : ∀ m, y m ∈ z.A) {b : K}
    (hb : b ∈ z.A) (P : Polynomial (MvPolynomial μ ℤ)) (h : P.eval₂ (aeval y).toRingHom b = 0) :
    P.eval₂ (aeval (z.val ∘ y)).toRingHom (z.val b) = 0 := by
  let ψ : MvPolynomial μ ℤ →+* z.A := (aeval fun m => (⟨y m, hy m⟩ : z.A)).toRingHom
  have h1 : z.A.subtype.comp ψ = (aeval y).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · exact RingHom.congr_fun (RingHom.ext_int ((z.A.subtype.comp ψ).comp C) (((aeval y).toRingHom).comp C)) r
    · simp [ψ]
  have h2 : z.φ.comp ψ = (aeval (z.val ∘ y)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · exact RingHom.congr_fun (RingHom.ext_int ((z.φ.comp ψ).comp C) (((aeval (z.val ∘ y)).toRingHom).comp C)) r
    · simp [ψ, FieldValuedPoint.val, hy i]
  have h3 : P.eval₂ ψ ⟨b, hb⟩ = 0 := by
    apply Subtype.ext
    have := Polynomial.hom_eval₂ P ψ z.A.subtype ⟨b, hb⟩
    rw [h1] at this
    show z.A.subtype _ = z.A.subtype 0
    rw [map_zero]
    exact this.trans h
  have h4 := Polynomial.hom_eval₂ P ψ z.φ ⟨b, hb⟩
  rw [h3, map_zero, h2] at h4
  have h5 : z.φ ⟨b, hb⟩ = z.val b := by simp [FieldValuedPoint.val, hb]
  rw [← h5]
  exact h4.symm

theorem two_le_twice_floor_exp_add_one (k : ℕ) : 2 ≤ size k :=
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem size_sq_le_next_genus_bound (a L : ℕ) : size (L + submodule_dimension_bound_of_span a 3) * size (L + submodule_dimension_bound_of_span a 3) ≤ size (L + submodule_dimension_bound_of_span a 4) := by
  have hc : submodule_dimension_bound_of_span a 3 + 1 ≤ submodule_dimension_bound_of_span a 4 := by
    unfold submodule_dimension_bound_of_span
    have h1 : 1 ≤ (1000 * (a + 1)) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h2 : (1000 * (a + 1)) ^ 4 = (1000 * (a + 1)) ^ 3 * (1000 * (a + 1)) := pow_succ _ _
    nlinarith
  calc size (L + submodule_dimension_bound_of_span a 3) * size (L + submodule_dimension_bound_of_span a 3) = size (L + submodule_dimension_bound_of_span a 3 + 1) := by
        unfold size; rw [pow_succ, pow_mul, sq]
    _ ≤ size (L + submodule_dimension_bound_of_span a 4) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem height_le_of_sum_bounds (X B B' d : ℕ) (hX : 2 ≤ X) (hB : 2 ≤ B) (hB' : B * B ≤ B') :
    max 1 ((B : ℝ) * (X : ℝ) ^ B * ((X : ℝ) ^ B) ^ d) ≤ (X : ℝ) ^ ((d + 1) * B') := by
  have h1 : B ≤ X ^ B := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX B)
  have h2 : B * (d + 2) ≤ (d + 1) * B' :=
    calc B * (d + 2) ≤ (d + 1) * (2 * B) := by nlinarith
      _ ≤ (d + 1) * (B * B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right B hB)
      _ ≤ (d + 1) * B' := Nat.mul_le_mul_left _ hB'
  have h3 : B * X ^ B * (X ^ B) ^ d ≤ X ^ ((d + 1) * B') :=
    calc B * X ^ B * (X ^ B) ^ d ≤ X ^ B * X ^ B * (X ^ B) ^ d := by gcongr
      _ = X ^ (B * (d + 2)) := by ring
      _ ≤ X ^ ((d + 1) * B') := Nat.pow_le_pow_right (by omega) h2
  have h4 : 1 ≤ X ^ ((d + 1) * B') := Nat.one_le_pow _ _ (by omega)
  refine max_le ?_ ?_
  · exact_mod_cast h4
  · exact_mod_cast h3

theorem coefficient_height_nat_cast {μ : Type} (N : ℕ) : exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (C (N : ℤ) : MvPolynomial μ ℤ) = N := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height]
  · have : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height, support_C]
    simp only [this, ↓reduceIte, Finset.sum_singleton, coeff_C]
    simp

end integral_absolute_value_bound

open integral_absolute_value_bound in
theorem integral_abs_bound_of_polynomial_relation : integral_absolute_value_bound := by
  intro hIE F _ _ 𝒢 a X L d μ _ y b w hs ha hX hμ hy hb hint hw hyw
  obtain ⟨P, N, hN, hlc, h_loc_18716, exi_115⟩ :=
    hIE a X L 𝒢.s 𝒢.K μ 𝒢.T y b 𝒢.basis hs ha hX hμ (fun m => (hy m).2) hb.2 hint
  generalize h_arg_4920 : size (L + submodule_dimension_bound_of_span a 3) = B at h_loc_18716
  set φ : MvPolynomial μ ℤ →+* F := (aeval (𝒢.z.val ∘ y)).toRingHom with hφ
  have h_loc_18825 : φ P.leadingCoeff = (N : F) := by simp [hφ, hlc]
  have hNF : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have h_ne_zero_1132 : φ P.leadingCoeff ≠ 0 := h_loc_18825 ▸ hNF
  set p := P.map φ with hp
  have hpne : p ≠ 0 := by
    intro h0
    have := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero φ h_ne_zero_1132
    rw [← hp, h0, Polynomial.leadingCoeff_zero] at this
    exact h_ne_zero_1132 this.symm
  have scaled_root_bound : p.eval (𝒢.z.val b) = 0 := by
    rw [hp, Polynomial.eval_map]
    exact polynomial_eval_mem_and_residue 𝒢.z y (fun m => (hy m).1) hb.1 P exi_115
  have exists_weighted_homogeneous_monic_relation : p.natDegree = P.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ h_ne_zero_1132
  have h_loc_7461 : p.leadingCoeff = (N : F) := by
    rw [hp, Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero φ h_ne_zero_1132, h_loc_18825]
  have hcoeff : ∀ i, w (p.coeff i) ≤ (X : ℝ) ^ B := by
    intro i
    rw [hp, Polynomial.coeff_map]
    refine (valuation_aeval_bound_2 w _ hyw _).trans ?_
    exact_mod_cast (h_loc_18716.2 i).2
  have hS : ∑ i ∈ Finset.range p.natDegree, w (p.coeff i) ≤ (B : ℝ) * (X : ℝ) ^ B := by
    calc ∑ i ∈ Finset.range p.natDegree, w (p.coeff i) ≤ ∑ _i ∈ Finset.range p.natDegree, (X : ℝ) ^ B :=
          Finset.sum_le_sum fun i _ => hcoeff i
      _ = p.natDegree * (X : ℝ) ^ B := by simp
      _ ≤ (B : ℝ) * (X : ℝ) ^ B := by
          gcongr
          rw [exists_weighted_homogeneous_monic_relation]
          exact_mod_cast h_loc_18716.1
  have h_le_6503 : (N : ℝ) ≤ (X : ℝ) ^ B := by
    have h := (h_loc_18716.2 P.natDegree).2
    rw [← Polynomial.leadingCoeff, hlc, coefficient_height_nat_cast] at h
    exact_mod_cast h
  have h_le_5601 : 0 < w (N : F) := w.pos hNF
  have h_loc_1758 := hw N hN.ne'
  have height_ratio_le : (∑ i ∈ Finset.range p.natDegree, w (p.coeff i)) / w p.leadingCoeff ≤
      (B : ℝ) * (X : ℝ) ^ B * ((X : ℝ) ^ B) ^ d := by
    rw [h_loc_7461, div_le_iff₀ h_le_5601]
    have hS0 : 0 ≤ ∑ i ∈ Finset.range p.natDegree, w (p.coeff i) := Finset.sum_nonneg fun _ _ => w.nonneg _
    have hlo_126 : (N : ℝ) ^ d ≤ ((X : ℝ) ^ B) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) h_le_6503 d
    have hBX : 0 ≤ (B : ℝ) * (X : ℝ) ^ B := by positivity
    calc ∑ i ∈ Finset.range p.natDegree, w (p.coeff i)
        ≤ (∑ i ∈ Finset.range p.natDegree, w (p.coeff i)) * (w (N : F) * (N : ℝ) ^ d) := le_mul_of_one_le_right hS0 h_loc_1758
      _ ≤ ((B : ℝ) * (X : ℝ) ^ B) * (w (N : F) * ((X : ℝ) ^ B) ^ d) := by
          gcongr
      _ = _ := by ring
  calc w (𝒢.z.val b) ≤ max 1 ((∑ i ∈ Finset.range p.natDegree, w (p.coeff i)) / w p.leadingCoeff) :=
        weighted_root_estimate w p hpne scaled_root_bound
    _ ≤ max 1 ((B : ℝ) * (X : ℝ) ^ B * ((X : ℝ) ^ B) ^ d) := max_le_max le_rfl height_ratio_le
    _ ≤ (X : ℝ) ^ ((d + 1) * size (L + submodule_dimension_bound_of_span a 4)) :=
        height_le_of_sum_bounds X B _ d hX (h_arg_4920 ▸ two_le_twice_floor_exp_add_one _) (h_arg_4920 ▸ size_sq_le_next_genus_bound a L)

end w_arith.V.number_field_polynomial_2
