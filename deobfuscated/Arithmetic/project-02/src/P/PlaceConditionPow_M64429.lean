import P.CutOutInWeight_M09808
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair

open Module

namespace FiniteSpan_3

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem place_condition_pow (hL : Bou_101) (P : Place_1 k F) {a : F} (ha : P.finrank_le_sum_local_contributions 0 a) (m : ℕ) :
    P.finrank_le_sum_local_contributions 0 (a ^ m) := by
  induction m with
  | zero => exact Or.inr (by rw [pow_zero, P.neighborhood_condition_prod hL.intermediate_field_polynomial_condition_holds_6])
  | succ m ih => simpa [pow_succ] using P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 ih ha

theorem local_order_vanishing (hL : Bou_101) {s s' : F} {Γ : Finset (Place_1 k F)} {W : Submodule k F}
    (hΓ : ∀ P ∈ Γ, P.valuation_pow_degree_le_of_total_degree_le s = 1 ∧ P.valuation_pow_degree_le_of_total_degree_le s' = 0) (hs' : s' ≠ 0)
    (hW : ∀ w ∈ W, (∀ P ∈ Γ, P.finrank_le_sum_local_contributions 0 w) ∧ ((∀ P ∈ Γ, P.finrank_le_sum_local_contributions 1 w) → w = 0))
    (n : ℕ) (w : Fin (n + 1) → F) (hw : ∀ i, w i ∈ W)
    (h : ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * w i = 0) : w 0 = 0 := by
  have hM := hL.intermediate_field_polynomial_condition_holds_6
  refine (hW _ (hw 0)).2 fun P hP => ?_
  obtain ⟨h1, h0⟩ := hΓ P hP
  have hs1 : P.finrank_le_sum_local_contributions 1 s := Or.inr h1.ge
  have hs0 : P.finrank_le_sum_local_contributions 0 s := P.place_order_antitone (by norm_num) hs1
  have h_ne_zero_1008 : P.finrank_le_sum_local_contributions 0 s' := Or.inr h0.ge
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero, Fin.val_succ] at h
  have h_mem_588 : P.finrank_le_sum_local_contributions 1 (∑ i : Fin n, s ^ ((i : ℕ) + 1) * s' ^ (n - ((i : ℕ) + 1)) * w i.succ) := by
    refine P.local_bound_sum hL.to_add_valuation_1 _ 1 _ fun i _ => ?_
    have hp : P.finrank_le_sum_local_contributions (0 + 1) (s ^ (i : ℕ) * s) := P.place_bound_const_mul hM (place_condition_pow hL P hs0 _) hs1
    rw [← pow_succ] at hp
    have := P.place_bound_const_mul hM (P.place_bound_const_mul hM hp (place_condition_pow hL P h_ne_zero_1008 (n - ((i : ℕ) + 1))))
      ((hW _ (hw i.succ)).1 P hP)
    exact P.place_order_antitone (by norm_num) this
  have hhead : P.finrank_le_sum_local_contributions 1 (s' ^ n * w 0) := by
    rw [eq_neg_of_add_eq_zero_left h]
    exact P.local_bound_neg hM h_mem_588
  by_cases hw0 : w 0 = 0
  · exact Or.inl hw0
  rcases hhead with hz | hz
  · exact absurd hz (mul_ne_zero (pow_ne_zero _ hs') hw0)
  refine Or.inr ?_
  rw [hM k F P _ _ (pow_ne_zero _ hs') hw0, P.valuation_exponent_pow hM hs', h0, mul_zero, zero_add] at hz
  exact hz

theorem local_contribution_dichotomy (hL : Bou_101) {s s' : F} {Γ : Finset (Place_1 k F)} {W : Submodule k F}
    (hΓ : ∀ P ∈ Γ, P.valuation_pow_degree_le_of_total_degree_le s = 1 ∧ P.valuation_pow_degree_le_of_total_degree_le s' = 0) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (hW : ∀ w ∈ W, (∀ P ∈ Γ, P.finrank_le_sum_local_contributions 0 w) ∧ ((∀ P ∈ Γ, P.finrank_le_sum_local_contributions 1 w) → w = 0)) (n : ℕ) :
    ∀ w : Fin (n + 1) → F, (∀ i, w i ∈ W) →
      ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * w i = 0 → ∀ i, w i = 0 := by
  induction n with
  | zero =>
    intro w hw h i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact local_order_vanishing hL hΓ hs' hW 0 w hw h
  | succ n ih =>
    intro w hw h
    have h0 := local_order_vanishing hL hΓ hs' hW (n + 1) w hw h
    rw [Fin.sum_univ_succ, h0, mul_zero, zero_add] at h
    have hsum : s * ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * w i.succ = 0 := by
      rw [Finset.mul_sum, ← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, Nat.add_sub_add_right, pow_succ]
      ring
    have h_mem_588 := ih (fun i => w i.succ) (fun i => hw _) ((mul_eq_zero.mp hsum).resolve_left hs)
    intro i
    exact Fin.cases h0 h_mem_588 i

def bivariate_to_trivariate_substitution (s s' : F) (W : Submodule k F) (n : ℕ) : (Fin (n + 1) → W) →ₗ[k] F where
  toFun w := ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * (w i : F)
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum]

end FiniteSpan_3

open FiniteSpan_3 in
theorem valuation_of_finite_generators : tower_constants_of_height_interpolation := by
  intro hL k F _ _ _ _ s s' Γ W n hs hs' hΓ h_loc_18103 hW
  have hinj : Function.Injective (bivariate_to_trivariate_substitution s s' W n) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    change ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * (w i : F) = 0 at hw
    have h0 := local_contribution_dichotomy hL hΓ hs hs' hW n (fun i => (w i : F)) (fun i => (w i).2) hw
    funext i
    exact Subtype.ext (h0 i)
  have hmem : ∀ x ∈ ({s, s'} : Set F), x ∈ Submodule.span k {s, s'} := fun x hx =>
    Submodule.subset_span hx
  have hrange : LinearMap.range (bivariate_to_trivariate_substitution s s' W n) ≤
      (Submodule.span k {s, s'} ^ n * W : Submodule k F) := by
    rintro _ ⟨w, rfl⟩
    change ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * (w i : F) ∈ _
    refine Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul ?_ (w i).2
    have hp := Submodule.mul_mem_mul
      (Submodule.pow_mem_pow _ (hmem s (by simp)) (i : ℕ))
      (Submodule.pow_mem_pow _ (hmem s' (by simp)) (n - i))
    rwa [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp i.2)] at hp
  have : Module.Finite k (Submodule.span k {s, s'} ^ n * W : Submodule k F) :=
    Module.Finite.iff_fg.mpr ((Submodule.FG.pow (Submodule.fg_span (Set.toFinite _)) n).mul
      (Module.Finite.iff_fg.mp h_loc_18103))
  calc (n + 1) * finrank k W = finrank k (Fin (n + 1) → W) := by
        simp [Module.finrank_pi_fintype]
    _ = finrank k (LinearMap.range (bivariate_to_trivariate_substitution s s' W n)) :=
        (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ _ := Submodule.finrank_mono hrange

end w_arith.IntermediateFieldIndependence_2.Pair
