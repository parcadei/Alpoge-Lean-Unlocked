module

public import P.WeightedIrreducibilityBounds_M39054

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1
open Flat (half_support_integral)

def smul_aeval_mem_of_integral (L : Type) [DecidableEq L] : Finset (MarkedLabel L) := {.o, .z}

theorem origin_mem_marked_labels {L : Type} [DecidableEq L] : MarkedLabel.o ∈ smul_aeval_mem_of_integral L := by simp [smul_aeval_mem_of_integral]

theorem FinitelyIndexedTypes.half_support_integral_bound (H : FinitelyIndexedTypes) {h : ℝ} (hh : 0 ≤ h) (s : ℝ) : h ≤ half_support_integral fun v : smul_aeval_mem_of_integral H.L => H.exists_alg_closed_valuation_extension h s v :=
  (dist_zero_vertical hh).ge.trans (dist_le_half_support_integral (fun v : smul_aeval_mem_of_integral H.L => H.exists_alg_closed_valuation_extension h s v) ⟨.o, origin_mem_marked_labels⟩ ⟨.z, by simp [smul_aeval_mem_of_integral]⟩)

theorem FinitelyIndexedTypes.valuation_extension_le (H : FinitelyIndexedTypes) {h s R : ℝ} (hh : 0 ≤ h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    half_support_integral (H.exists_alg_closed_valuation_extension h s) ≤ s + Real.pi * R := by
  refine half_support_integral_le _ (hh.trans hs) hR ?_
  rintro (_ | _ | _ | l)
  exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, hs⟩, rfl⟩, .inr ⟨s, ⟨hh.trans hs, le_rfl⟩, rfl⟩, .inl (hd l)]

namespace WeightedIrreducibilityBounds
variable {H : FinitelyIndexedTypes} {K : Type} [Fintype K] {A B C : WeightedIrreducibilityBounds H K} (F : Flat) {h s G : ℝ}

abbrev ex (A : WeightedIrreducibilityBounds H K) (F : Flat) (h s G : ℝ) : ℝ := (A.finite_variable_family_of_weighted_bounds h s).ex F G

theorem BasedComparisonFamily.ex_le_exp_mul (hr : A.BasedComparisonFamily B) (hG : 0 < G) : A.ex F h s G ≤ B.ex F h s G := (hr.prime_degree_bounds_map_cast_int_matrix h s).ex_le_exp_mul F hG

open Classical in
@[reducible] def mat_100 (A : WeightedIrreducibilityBounds H K) (p : A.O → A.Z → Prop) : WeightedIrreducibilityBounds H K :=
  { A with T := fun a b k x => if p a b then A.T a b k x else 0 }

theorem restricted_ex_le (A : WeightedIrreducibilityBounds H K) (α : A.O → ℕ) (β : A.Z → ℕ) (e : ℕ) (he : ∀ a b k x, A.T a b k x ≠ 0 → e ≤ α a + β b)
    (hG : 0 < G) : (A.mat_100 fun a b => α a + β b = e).ex F h s G ≤ A.ex F h s G := by
  let g : ∀ v, (A.finite_variable_family_of_weighted_bounds h s).X v → ℕ := MarkedLabel.rec α β (fun _ => 0) fun _ _ => 0
  have hg : ∀ x : ∀ v, (A.finite_variable_family_of_weighted_bounds h s).X v, ∑ v, g v (x v) = α (x .o) + β (x .z) := fun x => by
    rw [MarkedLabel.sum_eq]
    simp [g]
  have := (polynomial_growth_weight_slice (A.finite_variable_family_of_weighted_bounds h s) g e fun x hx => hg x ▸ he _ _ _ _ hx).ex_le_exp_mul F hG
  simp only [hg] at this
  convert this using 1
  refine congrArg (fun T => ((A.finite_variable_family_of_weighted_bounds h s).restrict_ultrascale T).ex F G) (funext fun x => ?_)
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

def scaled_pair_sum (A B : WeightedIrreducibilityBounds H K) (h s : ℝ) : ∀ v, ((A ⊞ B).finite_variable_family_of_weighted_bounds h s).X v → Bool :=
  MarkedLabel.rec Sum.isLeft Sum.isLeft (fun _ => true) fun _ _ => true

theorem scaled_pair_sum_condition (A B : WeightedIrreducibilityBounds H K) (h s : ℝ) : ((A ⊞ B).finite_variable_family_of_weighted_bounds h s).variable_family_compatibility (smul_aeval_mem_of_integral H.L) (scaled_pair_sum A B h s) := by
  intro x hx
  obtain ⟨a, b, k, x, rfl⟩ := MarkedLabel.derivation_embedding_induction x
  have hab : a.isLeft = b.isLeft := by
    rcases a with a | a <;> rcases b with b | b <;> first | rfl | exact absurd rfl hx
  intro u hu v wed_100
  simp only [smul_aeval_mem_of_integral, mem_insert, mem_singleton] at hu wed_100
  rcases hu with rfl | rfl <;> rcases wed_100 with rfl | rfl
  exacts [rfl, hab, hab.symm, rfl]

omit [Fintype K] in
theorem left_comparison_into_sum (A B : WeightedIrreducibilityBounds H K) : A.BasedComparisonFamily ((A ⊞ B).mat_100 fun a _ => a.isLeft = true) :=
  .based_comparison_of_weight_le .inl .inl (fun _ _ => by funext k x; simp) fun _ => le_rfl

omit [Fintype K] in
theorem right_comparison_into_sum (A B : WeightedIrreducibilityBounds H K) : B.BasedComparisonFamily ((A ⊞ B).mat_100 fun a _ => a.isLeft = false) :=
  .based_comparison_of_weight_le .inr .inr (fun _ _ => by funext k x; simp) fun _ => le_rfl

omit [Fintype K] in
theorem left_sum_restriction_comparison (A B : WeightedIrreducibilityBounds H K) : ((A ⊞ B).mat_100 fun a _ => a.isLeft = true).BasedComparisonFamily A := by
  classical
  refine ⟨Sum.elim (fun a a' => if a' = a then 1 else 0) 0, Sum.elim (fun b b' => if b' = b then 1 else 0) 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl
    · exact absurd rfl h

omit [Fintype K] in
theorem right_sum_restriction_comparison (A B : WeightedIrreducibilityBounds H K) : ((A ⊞ B).mat_100 fun a _ => a.isLeft = false).BasedComparisonFamily B := by
  classical
  refine ⟨Sum.elim 0 fun a a' => if a' = a then 1 else 0, Sum.elim 0 fun b b' => if b' = b then 1 else 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' h
    · exact absurd rfl h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl

theorem ex_add_le (A B : WeightedIrreducibilityBounds H K) (hG : 0 < G) (hV : half_support_integral (H.exists_alg_closed_valuation_extension h s) ≤ G) :
    (A ⊞ B).ex F h s G ≤ A.ex F h s G + B.ex F h s G := by
  let T : Bool → (∀ v, ((A ⊞ B).finite_variable_family_of_weighted_bounds h s).X v) → ℚ := fun c =>
    (((A ⊞ B).mat_100 fun a _ => a.isLeft = c).finite_variable_family_of_weighted_bounds h s).T
  have hT : ∑ c, T c = ((A ⊞ B).finite_variable_family_of_weighted_bounds h s).T := by
    funext x
    rw [Fintype.sum_bool]
    cases hx : (x .o).isLeft <;> simp [T, hx]
  have := FiniteVariableFamily.ex_sum_le_sum F ((A ⊞ B).finite_variable_family_of_weighted_bounds h s) T hG hV
  rw [hT, Fintype.sum_bool] at this
  exact this.trans (add_le_add ((left_sum_restriction_comparison A B).ex_le_exp_mul F hG) ((right_sum_restriction_comparison A B).ex_le_exp_mul F hG))

theorem add_ex_le (A B : WeightedIrreducibilityBounds H K) (hG : 0 < G) (hh : G ≤ h) :
    A.ex F h s G + B.ex F h s G ≤ (A ⊞ B).ex F h s G := by
  have := FiniteVariableFamily.fiber_ex_bound F ((A ⊞ B).finite_variable_family_of_weighted_bounds h s) (smul_aeval_mem_of_integral H.L) (scaled_pair_sum A B h s) (scaled_pair_sum_condition A B h s) origin_mem_marked_labels hG
    (hh.trans (H.half_support_integral_bound (hG.le.trans hh) s))
  rw [Fintype.sum_bool] at this
  exact (add_le_add ((left_comparison_into_sum A B).ex_le_exp_mul F hG) ((right_comparison_into_sum A B).ex_le_exp_mul F hG)).trans this

def Le (F : Flat) (h s G c : ℝ) (A B : WeightedIrreducibilityBounds H K) : Prop := ∀ Z : WeightedIrreducibilityBounds H K, (A ⊞ Z).ex F h s G ≤ c * (B ⊞ Z).ex F h s G

variable {F} {c c' : ℝ}

theorem BasedComparisonFamily.le (hr : A.BasedComparisonFamily B) (hG : 0 < G) : Le F h s G 1 A B := fun Z => by
  rw [one_mul]
  exact (hr.leading_term_add_of_vanish Z).ex_le_exp_mul F hG

theorem Le.trans (h₁ : Le F h s G c A B) (h₂ : Le F h s G c' B C) (hc : 0 ≤ c) : Le F h s G (c * c') A C := fun Z =>
  (h₁ Z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂ Z) hc)

theorem Le.comparison_trans_of_based_1 (h₁ : Le F h s G c A B) (h₂ : B.BasedComparisonFamily C) (hc : 0 ≤ c) (hG : 0 < G) : Le F h s G c A C := by
  simpa only [mul_one] using h₁.trans (h₂.le hG) hc

theorem BasedComparisonFamily.comparison_trans_of_based (h₁ : A.BasedComparisonFamily B) (h₂ : Le F h s G c B C) (hG : 0 < G) : Le F h s G c A C := by
  simpa only [one_mul] using (h₁.le hG).trans h₂ zero_le_one

theorem Le.leading_term_add_of_vanish (h₁ : Le F h s G c A B) (C : WeightedIrreducibilityBounds H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (A ⊞ C) (B ⊞ C) := fun Z =>
  ((sum_assoc_comparison A C Z).ex_le_exp_mul F hG).trans ((h₁ _).trans (mul_le_mul_of_nonneg_left ((comparison_add_assoc B C Z).ex_le_exp_mul F hG) hc))

theorem Le.comparison_add_left (h₁ : Le F h s G c A B) (C : WeightedIrreducibilityBounds H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (C ⊞ A) (C ⊞ B) :=
  (weighted_sum_commutes_up_to_comparison C A).comparison_trans_of_based ((h₁.leading_term_add_of_vanish C hc hG).comparison_trans_of_based_1 (weighted_sum_commutes_up_to_comparison B C) hc hG) hG

end WeightedIrreducibilityBounds
end Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1
