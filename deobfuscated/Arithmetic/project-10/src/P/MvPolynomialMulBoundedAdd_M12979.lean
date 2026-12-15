module
public import P.EvalFramedExponent_M05337
public import P.CoefficientHeightMonomialLe_M81379
public import P.Bounded_M62184

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.four_term_bounds.AnalyticPolynomial_1
open Ari_102 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.DifferentialExactness w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

section Calculus
variable {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} {q q' : Polynomial (MvPolynomial σ ℤ)}

theorem bounded_of_lift (h : Bounded_1 a P) (hab : a ≤ b) : Bounded_1 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

theorem bounded_zero_1 : Bounded_1 a (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem bounded_of_variable_or_constant : Bounded_1 a (1 : MvPolynomial σ ℤ) := ⟨by simp, coefficient_height_one.le.trans Nat.one_le_two_pow⟩

theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, (coefficient_height_monomial_le (Finsupp.single i 1) 1).le.trans (by norm_num)⟩

theorem mv_polynomial_mul_bounded_add (h : Bounded_1 a P) (h' : Bounded_1 b Q) : Bounded_1 (a + b) (P * Q) :=
  (polynomial_growth_principle_1 σ 2 a b P Q le_rfl).2.2.2.1 h h'

theorem bounded_pow_1 (h : Bounded_1 a P) {k n : ℕ} (hk : k ≤ n) : Bounded_1 (a * n) (P ^ k) := by
  refine bounded_of_lift ?_ (Nat.mul_le_mul_left a hk)
  clear hk
  induction k with
  | zero => exact pow_zero P ▸ bounded_of_variable_or_constant
  | succ k ih => exact pow_succ P k ▸ mv_polynomial_mul_bounded_add ih h

theorem bounded_finset_prod {ι : Type} (t : Finset ι) {f : ι → MvPolynomial σ ℤ} (h : ∀ i, Bounded_1 a (f i)) {n : ℕ}
    (hn : t.card ≤ n) : Bounded_1 (a * n) (∏ i ∈ t, f i) := by
  classical
  refine bounded_of_lift ?_ (Nat.mul_le_mul_left a hn)
  clear hn
  induction t using Finset.induction_on with
  | empty => exact bounded_of_variable_or_constant
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_add_one, add_comm]
    exact mv_polynomial_mul_bounded_add (h i) ih

theorem bounded_rename_of_le {τ : Type} (e : σ → τ) (h : Bounded_1 a P) : Bounded_1 (2 * a) (rename e P) := by
  rw [rename_eq_aeval]
  exact bounded_of_lift ((polynomial_growth_principle_1 σ 2 a 1 P P le_rfl).2.2.2.2.2 τ (X ∘ e) h fun i => degree_coeff_bound_variable (e i))
    (by omega)

theorem height_polynomial_bound_mono_1 (h : height_polynomial_bound a q) (hab : a ≤ b) : height_polynomial_bound b q :=
  ⟨h.1.trans hab, fun k => bounded_of_lift (h.2 k) hab⟩

theorem height_bound_const_of_bounded (h : Bounded_1 a P) : height_polynomial_bound a (Polynomial.C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [h, bounded_zero_1]

theorem height_bound_variable : height_polynomial_bound 1 (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨Polynomial.natDegree_X_le, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [bounded_of_variable_or_constant, bounded_zero_1]

theorem height_bound_const_mul (h : Bounded_1 a P) (h' : height_polynomial_bound b q) : height_polynomial_bound (a + b) (Polynomial.C P * q) :=
  ⟨(Polynomial.natDegree_C_mul_le P q).trans (h'.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [Polynomial.coeff_C_mul]
    exact mv_polynomial_mul_bounded_add h (h'.2 k)⟩

theorem height_bound_option_product (h : height_polynomial_bound a q) (h' : height_polynomial_bound b q') : height_polynomial_bound (2 * (a + b)) (q * q') := by
  have deg : (q * q').natDegree ≤ a + b := Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1)
  refine ⟨deg.trans (by omega), fun k => ?_⟩
  by_cases hk : a + b < k
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (deg.trans_lt hk)]
    exact bounded_zero_1
  have term : ∀ x : ℕ × ℕ, Bounded_1 (a + b) (q.coeff x.1 * q'.coeff x.2) := fun x => mv_polynomial_mul_bounded_add (h.2 _) (h'.2 _)
  rw [Polynomial.coeff_mul]
  refine ⟨totalDegree_finsetSum_le fun x _ => (term x).1.trans (by omega), (coefficient_height_sum_le_2 _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (2 ^ (a + b)) fun x _ => (term x).2).trans ?_)⟩
  rw [Finset.Nat.card_antidiagonal, smul_eq_mul, two_mul (a + b), pow_add 2 (a + b) (a + b)]
  exact Nat.mul_le_mul_right _ ((Nat.succ_le_succ (not_lt.1 hk)).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self))

theorem height_polynomial_bound_pow (h : height_polynomial_bound a q) (l : ℕ) : height_polynomial_bound (4 ^ l * a) (q ^ l) := by
  induction l with
  | zero =>
    rw [pow_zero q, ← Polynomial.C_1]
    exact height_bound_const_of_bounded bounded_of_variable_or_constant
  | succ l ih =>
    have ha : a ≤ 4 ^ l * a := Nat.le_mul_of_pos_left a (by positivity)
    rw [pow_succ q, pow_succ' 4, mul_assoc]
    exact height_polynomial_bound_mono_1 (height_bound_option_product ih h) (by omega)

end Calculus

variable {γ Φ B : Type} [Fintype B] {s A : ℕ}

theorem polynomial_model_compatibility (𝓜 : ProjectiveImageCriterion γ s Φ B) (l c W D₀ : ℕ) (group_action_of_lie_data : FramedExponentData B s A) :
    projective_image_bound_1 𝓜 l c W D₀ (framed_exponent_presentation 𝓜 A l c W D₀ group_action_of_lie_data) := by
  unfold projective_image_bound_1
  dsimp only
  refine ⟨fun f => by simp [framed_exponent_presentation], rfl, fun f => ⟨rfl, rfl⟩, fun f i => ⟨rfl, rfl⟩,
    fun κ S _ x Θ => ⟨?_, fun f => ⟨fun a => ?_, ?_, fun i => ?_, ?_, ?_, fun i Ξ => ?_⟩⟩⟩
  · simp only [framed_exponent_presentation, framed_image_polynomial, map_mul, map_pow, map_prod, residue_map_lift, eval_framed_exponent, residue_map_framed_variable,
      IsUnit.mul_iff, isUnit_pow_iff (by omega : l + 1 ≠ 0), isUnit_pow_iff (by omega : A + W + D₀ + 1 ≠ 0),
      IsUnit.prod_univ_iff, Prod.forall, Bool.forall_bool]
  · have h := congrArg (normalized_residue_map κ x) (framed_polynomial_factor_identity 𝓜 A l (A + W + D₀ + 1) f (j := 1) (a := 0) (b := 0)
      (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, residue_map_lift, eval_framed_exponent, residue_map_framed_variable] at h
    simp only [framed_exponent_presentation, Sum.elim_inl, residue_weighted_map_mul, residue_weighted_map_const, weighted_residue_substitution, map_mul, residue_map_framed_variable]
    linear_combination (x (.inr (f, true)) * residue_weighted_subobject κ (fun i => x (.inl i)) Θ (𝓜.el a)) * h
  · simp only [framed_exponent_presentation, Sum.elim_inr, Sum.elim_inl, residue_weighted_map_mul, residue_weighted_map_const, map_mul, residue_map_framed_variable]
  · have he := f.framed_exponent_bounds i
    have h := congrArg (normalized_residue_map κ x) (framed_polynomial_factor_identity 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (-(f.witt_root_ceiling_bounds i + f.exi_112)).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, residue_map_lift, eval_framed_exponent, residue_map_framed_variable] at h
    simp only [framed_exponent_presentation, Sum.elim_inr, residue_weighted_map_mul, residue_weighted_map_const, weighted_residue_pow, weighted_residue_substitution, map_mul, map_pow, eval_framed_exponent]
    linear_combination (x (.inr (f, false)) ^ (f.witt_root_ceiling_bounds i + f.exi_112).toNat *
      residue_weighted_subobject κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.inv (𝓜.fr f.1 i)))) * h
  · have hu := f.framed_exponent_bound_le_weight l c W
    have h := congrArg (normalized_residue_map κ x) (framed_polynomial_factor_identity 𝓜 A l (A + W + D₀ + 1) f (j := l)
      (a := f.framed_exponent_bound_1 l c W) (b := D₀) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, residue_map_lift, eval_framed_exponent, residue_map_framed_variable] at h
    simp only [framed_exponent_presentation, residue_weighted_map_mul, residue_weighted_map_const, weighted_residue_pow, weighted_residue_substitution]
    linear_combination (residue_weighted_subobject κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.normalized_coordinate_ratio f.1)) ^ l) * h
  · simp only [framed_exponent_presentation, Option.elim, residue_weighted_map_mul, residue_weighted_map_const, map_mul, eval_framed_exponent]
  · have he := f.framed_exponent_bounds i
    have h := congrArg (normalized_residue_map κ x) (framed_polynomial_factor_identity 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (f.witt_root_ceiling_bounds i).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, residue_map_lift, eval_framed_exponent, residue_map_framed_variable] at h
    simp only [framed_exponent_presentation, Option.elim, residue_weighted_map_mul, residue_weighted_map_const, residue_weighted_subobject_X, weighted_residue_pow, map_mul, map_pow, eval_framed_exponent]
    linear_combination (x (.inr (f, false)) ^ (-f.witt_root_ceiling_bounds i).toNat * Ξ) * h

def polynomial_degree_majorant (b n l E : ℕ) : ℕ := 2 * b * (l + 1) + 2 * E * n + 3 * E + 4 ^ l * (2 * b) + 1

theorem framed_polynomial_bound {𝓜 : ProjectiveImageCriterion γ s Φ B} {b n l c W D₀ E g : ℕ} (h : projective_coset_condition b 𝓜)
    (hn : Fintype.card (FramedExponentData B s A) ≤ n) (hE : A + W + D₀ + 1 ≤ E) (hg : polynomial_degree_majorant b n l E ≤ g)
    (group_action_of_lie_data : FramedExponentData B s A) : parametric_polynomial_condition_1 g (framed_exponent_presentation 𝓜 A l c W D₀ group_action_of_lie_data) := by
  classical
  obtain ⟨hdl, hW, h_le_2620, hmp, -⟩ := h
  have exists_polynomial_lift_with_support : ∀ {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}, height_polynomial_bound b q →
      height_polynomial_bound (2 * b) (q.map (framed_variable_embedding γ B s A)) := fun hq =>
    ⟨Polynomial.natDegree_map_le.trans (hq.1.trans (by omega)), fun k => by
      rw [Polynomial.coeff_map]
      exact bounded_rename_of_le _ (hq.2 k)⟩
  have dl : Bounded_1 (2 * b) (framed_variable_embedding γ B s A 𝓜.dl) := bounded_rename_of_le _ hdl
  have u : ∀ f : FramedExponentData B s A, Bounded_1 1 (framed_exponent_polynomial (γ := γ) f) := fun _ => degree_coeff_bound_variable _
  have w : ∀ f : FramedExponentData B s A, Bounded_1 1 (framed_exponent_polynomial_1 (γ := γ) f) := fun _ => degree_coeff_bound_variable _
  have distinguished_exponent_value : ∀ f : FramedExponentData B s A, Bounded_1 (2 * E) ((framed_exponent_polynomial (γ := γ) f * framed_exponent_polynomial_1 f) ^ (A + W + D₀ + 1)) := fun f =>
    bounded_pow_1 (mv_polynomial_mul_bounded_add (u f) (w f)) hE
  have den : Bounded_1 (2 * b * (l + 1) + 2 * E * n) (framed_image_polynomial 𝓜 A l (A + W + D₀ + 1)) :=
    mv_polynomial_mul_bounded_add (bounded_pow_1 dl le_rfl) (bounded_finset_prod _ distinguished_exponent_value hn)
  have cof : ∀ f j x y, Bounded_1 (2 * b * (l + 1) + 2 * E * n + 1 * E + 1 * E)
      (framed_exponent_polynomial_3 𝓜 A l (A + W + D₀ + 1) f j x y) := fun f j x y =>
    mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (bounded_pow_1 dl (Nat.sub_le _ _))
      (bounded_finset_prod _ distinguished_exponent_value ((Finset.card_le_univ _).trans hn))) (bounded_pow_1 (u f) ((Nat.sub_le _ _).trans hE)))
      (bounded_pow_1 (w f) ((Nat.sub_le _ _).trans hE))
  have hb : 2 * b ≤ 4 ^ l * (2 * b) := Nat.le_mul_of_pos_left _ (by positivity)
  rw [polynomial_degree_majorant] at hg
  generalize 2 * b * (l + 1) + 2 * E * n = Z at den cof hg
  refine ⟨bounded_of_lift den (by omega), height_polynomial_bound_mono_1 (exists_polynomial_lift_with_support hW) (by omega),
    fun f => height_polynomial_bound_mono_1 (height_bound_const_mul (cof _ _ _ _) (height_polynomial_bound_pow (exists_polynomial_lift_with_support (h_le_2620 _)) l)) (by omega),
    ?_, ?_, ?_, ?_⟩
  · rintro f (a | _ | i)
    · exact height_polynomial_bound_mono_1 (height_bound_const_mul (mv_polynomial_mul_bounded_add (cof _ _ _ _) (w f)) (exists_polynomial_lift_with_support (h_le_2620 a))) (by omega)
    · exact height_polynomial_bound_mono_1 (height_bound_const_of_bounded (mv_polynomial_mul_bounded_add den (w f))) (by omega)
    · have he := f.framed_exponent_bounds i
      have hε : f.exi_112 ≤ 1 := by
        unfold FramedExponentData.exi_112
        split_ifs <;> omega
      have hk : (f.witt_root_ceiling_bounds i + f.exi_112).toNat ≤ E := by omega
      exact height_polynomial_bound_mono_1 (height_bound_const_mul (mv_polynomial_mul_bounded_add (cof _ _ _ _) (bounded_pow_1 (u f) hk)) (exists_polynomial_lift_with_support (h_le_2620 _)))
        (by omega)
  · rintro f (_ | i)
    · exact ⟨Nat.zero_le _, fun _ => bounded_zero_1⟩
    · exact height_polynomial_bound_mono_1 (exists_polynomial_lift_with_support (h_le_2620 _)) (by omega)
  · rintro f (_ | i)
    · exact height_polynomial_bound_mono_1 height_bound_variable (by omega)
    · exact height_polynomial_bound_mono_1 (exists_polynomial_lift_with_support (hmp _)) (by omega)
  · rintro f (_ | i)
    · exact height_polynomial_bound_mono_1 (height_bound_const_of_bounded (mv_polynomial_mul_bounded_add den (u f))) (by omega)
    · have he := f.framed_exponent_bounds i
      have hk : (-f.witt_root_ceiling_bounds i).toNat ≤ E := by omega
      exact height_polynomial_bound_mono_1 (height_bound_const_mul (mv_polynomial_mul_bounded_add (cof _ _ _ _) (bounded_pow_1 (u f) hk)) height_bound_variable)
        (by omega)

theorem card_framed_exponent_data_le {b A' : ℕ} (hB : Fintype.card B ≤ b) (hs : s ≤ b) (hA : A ≤ A') :
    Fintype.card (FramedExponentData B s A) ≤ b * (3 * (2 * A' + 1) ^ b) := by
  have card : Fintype.card (Set.Icc (-(A : ℤ)) A) ≤ 2 * A' + 1 := by
    have h := Int.card_fintype_Icc_of_le (a := -(A : ℤ)) (b := A) (by omega)
    omega
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul hB (Nat.mul_le_mul_left 3
    ((Nat.pow_le_pow_left card s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hs)))

end w_arith.exists_symplectic_action_with_shift.four_term_bounds.AnalyticPolynomial_1
