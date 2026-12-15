module
public import P.UniformCriterionIffCongruent_M26108
@[expose] public section
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FiniteSetMeasure
open FiniteMeasureModels
variable {Γ Δ Θ : Type}
theorem exists_pairwise_disjoint_renamings (I₁ A : Finset prime_measure_index) : ∃ (σ : ℕ → residue_coordinate_space) (J : ℕ → Finset prime_measure_index),
    (∀ i, residue_index_sets_compatible (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' => Disjoint (J i) (J i') := by
  choose g J blo_104 using exists_disjoint_translate I₁
  let R : ℕ → Finset prime_measure_index := fun n => n.rec A fun _ S => S ∪ J S
  have mono : Monotone R := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  exact ⟨_, _, fun n => (blo_104 (R n)).2, fun n => (blo_104 _).1.mono_right (Finset.union_subset_union le_rfl
    (mono n.zero_le)), (pairwise_disjoint_on _).2 fun i j hij => ((blo_104 _).1.mono_right
    Finset.subset_union_right).symm.mono_left (Finset.subset_union_right.trans (mono hij))⟩
theorem conditional_independence_of_observable {V : characteristic_locus → Θ} {Z : characteristic_locus → Γ} {W : characteristic_locus → Δ} (h : Indep W V) (int_109 : observable_relation Z V) :
    characteristic_locus_compatibility_1 V (exi_114 Z W) Z := by
  have hA := independent_expectation_mul (Indep.mono h.symm (fun ω ω' e => Prod.ext e (int_109 ω ω' e))
    (random_variable_relation_refl W) : Indep (exi_114 V Z) W)
  refine ⟨h.2.1, Loc.exi_114 (Loc.smooth_curve_pair_function h.2.1 int_109) h.1, Loc.smooth_curve_pair_function h.2.1 int_109, fun c ⟨z, w⟩ e => ?_⟩
  rcases eq_or_ne z e with rfl | h_le_5623
  · have e1 : (thi_100 fun ω => V ω = c ∧ exi_114 Z W ω = (z, w) ∧ Z ω = z) = _ := (frame_matrix_congr fun ω => by
      simp only [exi_114, Prod.mk.injEq]; tauto).trans (hA (fun p => p.1 = c ∧ p.2 = z) (· = w))
    have e2 : (thi_100 fun ω => exi_114 Z W ω = (z, w) ∧ Z ω = z) = _ := (frame_matrix_congr fun ω => by
      simp only [exi_114, Prod.mk.injEq]; tauto).trans
      (independent_expectation_mul (Indep.mono h.symm int_109 (random_variable_relation_refl W)) (· = z) (· = w))
    rw [e1, e2]; ring
  · have h0 : ∀ {p : characteristic_locus → Prop}, (∀ ω, p ω → exi_114 Z W ω = (z, w) ∧ Z ω = e) → thi_100 p = 0 := fun hp =>
      measure_eq_zero_of_forall_not fun ω h => h_le_5623 ((Prod.ext_iff.1 (hp ω h).1).1.symm.trans (hp ω h).2)
    rw [h0 fun _ h => h.2, h0 fun _ h => h, zero_mul, mul_zero]
theorem independent_given_unit {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') :
    characteristic_locus_compatibility_1 Z Z' fun _ => () := by
  refine ⟨h.1, h.2.1, Loc.comp h.1 fun _ => (), fun c z e => ?_⟩
  simp only [and_true]; rw [probability_eq_one_of_forall fun _ => trivial, mul_one]; exact h.2.2 c z
def omit_coordinate (Z : characteristic_locus → Γ) (W : ℕ → characteristic_locus → Δ) (i N : ℕ) : characteristic_locus → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  exi_114 Z fun ω l => W l ω
theorem observable_of_ne_omitted {Z : characteristic_locus → Γ} {W : ℕ → characteristic_locus → Δ} {i N j : ℕ} (hj : j < N) (hi : j ≠ i) :
    observable_relation (exi_114 Z (W j)) (omit_coordinate Z W i N) := by
  exact fun ω ω' e => Prod.ext (Prod.ext_iff.1 e).1 (congrFun (Prod.ext_iff.1 e).2 ⟨j, hj, hi⟩)
theorem indep_residue_coordinate_family {Z : characteristic_locus → Γ} {W : ℕ → characteristic_locus → Δ}
    (h : ∀ i, Indep (W i) (exi_114 Z fun ω (l : Fin i) => W l ω)) (i N : ℕ) :
    Indep (W i) (omit_coordinate Z W i N) := by
  have base : ∀ {N}, N ≤ i + 1 → Indep (W i) (omit_coordinate Z W i N) := fun _ =>
    Indep.mono (h i) (random_variable_relation_refl _) fun _ _ e => Prod.ext (Prod.ext_iff.1 e).1 (funext fun l =>
      congrFun (Prod.ext_iff.1 e).2 ⟨l, by omega⟩)
  induction N with | zero => exact base (Nat.zero_le _) | succ N ih => ?_
  by_cases hN : N + 1 ≤ i + 1; · exact base hN
  have hf : Indep (W N) (exi_114 (W i) (omit_coordinate Z W i N)) := Indep.mono (h N) (random_variable_relation_refl _)
    fun _ _ e => Prod.ext (congrFun (Prod.ext_iff.1 e).2 ⟨i, by omega⟩)
      (Prod.ext (Prod.ext_iff.1 e).1
      (funext fun l => congrFun (Prod.ext_iff.1 e).2 ⟨l.1, by omega⟩))
  refine Indep.mono (Indep.indep_pair_reassoc hf ih).2 (random_variable_relation_refl _) fun ω ω' e =>
    Prod.ext (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).1 (funext fun l => ?_)
  by_cases hl : l.1 = N
  · exact show W l.1 ω = W l.1 ω' by rw [hl]; exact (Prod.ext_iff.1 e).1
  · exact congrFun (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).2 ⟨l.1, by omega, l.2.2⟩
end Ari_102.PrimeLocalAnalysis.FiniteSetMeasure
