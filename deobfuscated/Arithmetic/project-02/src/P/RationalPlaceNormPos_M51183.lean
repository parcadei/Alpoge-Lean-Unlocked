module
public import P.ContractingGradedExpansion_M95733

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix w_arith.One w_arith.V.weighted_order_bound

namespace independent_family_bound

theorem filtered_witt_bound_comp {ι ι' : Type} {w : Option Nat.Primes} {ε : ℝ} {x u : ι' → ℚ} (j : ι → ι')
    (h : filtered_witt_bound w ε x u) : filtered_witt_bound w ε (x ∘ j) (u ∘ j) := by
  cases w with
  | none => exact fun l => h (j l)
  | some q =>
    obtain ⟨c, hc, hl⟩ := h
    exact ⟨c, hc, fun l => hl (j l)⟩

theorem rational_place_norm_mul (exists_bihomogeneous_coordinates : is_surjective_mod_prime.AbsoluteValueExtensionLaws) (w : Option Nat.Primes) (a b : ℚ) :
    rational_place_norm w (a * b) = rational_place_norm w a * rational_place_norm w b := by
  rw [← exists_bihomogeneous_coordinates.1, ← exists_bihomogeneous_coordinates.1, ← exists_bihomogeneous_coordinates.1, map_mul]

theorem rational_place_norm_pos_1 (exists_bihomogeneous_coordinates : is_surjective_mod_prime.AbsoluteValueExtensionLaws) (w : Option Nat.Primes) {a : ℚ} (ha : a ≠ 0) : 0 < rational_place_norm w a := by
  rw [← exists_bihomogeneous_coordinates.1]
  exact (is_surjective_mod_prime.exists_alg_closed_valuation_extension w).pos ha

theorem rational_place_norm_one (w : Option Nat.Primes) : rational_place_norm w 1 = 1 := by
  cases w <;> simp [rational_place_norm]

theorem rational_matrix_bound_reindex (exists_bihomogeneous_coordinates : is_surjective_mod_prime.AbsoluteValueExtensionLaws) {ι ι' κ κ' β β' : Type} [Fintype κ] [Fintype κ'] [Fintype β]
    [Fintype β'] [DecidableEq β] [DecidableEq β'] (x' : ι' → ℚ) (j : ι → ι') (V : Matrix κ ι ℚ)
    (U : Matrix β ι ℚ) (V' : Matrix κ' ι' ℚ) (U' : Matrix β' ι' ℚ) (P : Matrix κ' κ ℚ) (Q : Matrix β' κ ℚ)
    (R : Matrix β' β' ℚ) (e : β' ≃ β) {G G' : ℝ} (hG : G' ≤ G) (hV : V'.submatrix id j = P * V)
    (hU : U'.submatrix id j = Q * V + R * U.submatrix e id) (hR : R.det ≠ 0) (h : rational_matrix_bound_3 (x' ∘ j) V U G) :
    rational_matrix_bound_3 x' V' U' G' := by
  obtain ⟨o, ho, hne_106, hC⟩ := h
  obtain ⟨hfin, hsum, -⟩ := exists_bihomogeneous_coordinates.2.2 R.det hR
  refine ⟨fun w => o w + Real.log (rational_place_norm w R.det), (ho.union hfin).subset (Function.support_add _ _), ?_, ?_⟩
  · rw [finsum_add_distrib ho hfin, hsum, add_zero]
    linarith
  intro w C' C hball
  have hM : (C' * V' + C * U').submatrix id j = (C' * P + C * Q) * V + (C * R) * U.submatrix e id := by
    have h1 : (C' * V' + C * U').submatrix id j = C' * V'.submatrix id j + C * U'.submatrix id j := rfl
    rw [h1, hV, hU]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hE : (C * R).submatrix e.symm e.symm * U = ((C * R) * U.submatrix e id).submatrix e.symm id := by
    rw [← submatrix_mul_equiv (C * R) (U.submatrix e id) e.symm e.symm id]
    congr 1
    ext b l
    simp
  have key : ∀ b, filtered_witt_bound w 1 (x' ∘ j)
      (((C' * P + C * Q).submatrix e.symm id * V + (C * R).submatrix e.symm e.symm * U) b) := by
    intro b
    have hb := filtered_witt_bound_comp j (hball (e.symm b))
    have height_bihomogeneous_le : ((C' * P + C * Q).submatrix e.symm id * V + (C * R).submatrix e.symm e.symm * U) b =
        (C' * V' + C * U') (e.symm b) ∘ j := by
      rw [hE]
      change (((C' * P + C * Q) * V + (C * R) * U.submatrix e id).submatrix e.symm id) b = _
      rw [← hM]
      rfl
    rw [height_bihomogeneous_le]
    exact hb
  have dif_105 := hC w _ _ key
  rw [det_submatrix_equiv_self, det_mul, rational_place_norm_mul exists_bihomogeneous_coordinates] at dif_105
  have hpos := rational_place_norm_pos_1 exists_bihomogeneous_coordinates w hR
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hpos, ← div_eq_mul_inv, le_div_iff₀ hpos]
  exact dif_105

theorem matrix_bound_empty_right_iff {ι κ : Type} [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ) :
    rational_matrix_bound_3 x V (empty_row_matrix ι) G ↔ G ≤ 0 := by
  constructor
  · rintro ⟨o, ho, hG, hC⟩
    have hle : ∀ w, o w ≤ 0 := fun w => by
      have h1 := hC w 0 1 (fun a => a.elim)
      rw [det_isEmpty, rational_place_norm_one, Real.one_le_exp_iff] at h1
      linarith
    rw [finsum_eq_sum_of_support_subset o ho.coe_toFinset.symm.subset] at hG
    exact hG.trans (Finset.sum_nonpos fun w _ => hle w)
  · intro hG
    refine ⟨0, by simp, by simpa using hG, fun w C' C _ => ?_⟩
    rw [det_isEmpty, rational_place_norm_one]
    simp

theorem coordinate_bound_of_empty_left {ι κ : Type} [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ)
    (h : rational_matrix_bound_3 x (empty_row_matrix ι) V G) : matrix_coordinate_bound x V G := by
  obtain ⟨o, ho, hG, hC⟩ := h
  have hfin : (Function.support fun q : Nat.Primes => o (some q)).Finite :=
    ho.preimage (Option.some_injective _).injOn
  have exh_100 : ∀ q : Nat.Primes, 0 < Real.log (q : ℕ) := fun q =>
    Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hrows : ∀ (C : Matrix κ κ ℚ) a, ((0 : Matrix κ Empty ℚ) * empty_row_matrix ι + C * V) a = (C * V) a := by
    intro C a
    simp
  refine ⟨hfin.toFinset, fun q => o (some q) / Real.log (q : ℕ), o none, fun q hq => ?_, ?_,
    fun C analytic_geometry => ⟨fun q hq => ?_, fun hq => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hq
    simp [hq]
  · rw [finsum_option hfin] at hG
    rw [Finset.sum_congr rfl fun q _ => div_mul_cancel₀ _ (exh_100 q).ne',
      ← finsum_eq_sum_of_support_subset _ hfin.coe_toFinset.symm.subset]
    linarith
  · have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h1 := hC (some q) 0 C fun a => by rw [hrows]; exact hq a
    change ((padicNorm q C.det : ℚ) : ℝ) ≤ _ at h1
    rw [padicNorm.eq_zpow_of_nonzero analytic_geometry, Rat.cast_zpow, Rat.cast_natCast] at h1
    have tan_101 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    have h2 := Real.log_le_log (zpow_pos tan_101 _) h1
    rw [Real.log_zpow, Real.log_exp] at h2
    rw [div_le_iff₀ (exh_100 q)]
    push_cast at h2
    linarith
  · have h1 := hC none 0 C fun a l => by
      rw [hrows]
      change |(((C * V) a l / x l : ℚ) : ℝ)| ≤ 1
      exact_mod_cast hq a l
    change |((C.det : ℚ) : ℝ)| ≤ _ at h1
    have hpos : 0 < |((C.det : ℚ) : ℝ)| := abs_pos.2 (by exact_mod_cast analytic_geometry)
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_exp] at h2
    linarith

end independent_family_bound

open independent_family_bound in
theorem absolute_value_independence_of_extension_laws : independent_family_bound := by
  intro exists_bihomogeneous_coordinates
  refine ⟨?_, fun ι κ _ _ x V G => ⟨matrix_bound_empty_right_iff x V G, coordinate_bound_of_empty_left x V G⟩⟩
  intro ι ι' κ κ' β β' _ _ _ _ _ _ x' j V U V' U' P Q R e G G' hG hV hU hR h
  exact rational_matrix_bound_reindex exists_bihomogeneous_coordinates x' j V U V' U' P Q R e hG hV hU hR h

end w_arith.V.number_field_polynomial_2
