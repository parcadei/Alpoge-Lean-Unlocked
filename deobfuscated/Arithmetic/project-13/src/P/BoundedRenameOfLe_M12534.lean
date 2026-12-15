import P.Sized_M19029
import P.ProjectiveImageCriterion_M00680

section

noncomputable section
namespace w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V.EffectiveForm_1

namespace bombieri_lang_height_bounds_1

def mvp_100 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem absolute_size_eq_sum_of_support_subset_1 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (h : P.support ⊆ s) :
    mvp_100 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem coe_107 {σ : Type} (P Q : MvPolynomial σ ℤ) : mvp_100 (P + Q) ≤
    mvp_100 P + mvp_100 Q := by
  classical
  rw [absolute_size_eq_sum_of_support_subset_1 (P + Q) _ support_add, absolute_size_eq_sum_of_support_subset_1 P (P.support ∪ Q.support)
    Finset.subset_union_left, absolute_size_eq_sum_of_support_subset_1 Q
        (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem sum_101 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvp_100 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvp_100 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvp_100]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coe_107 _ _).trans (Nat.add_le_add_left ih _)

theorem sum_nat_abs_coeff_monomial_2 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : mvp_100 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, mvp_100]
  · simp [mvp_100, support_monomial, hc]

theorem sum_nat_abs_coeff_neg {σ : Type} (P : MvPolynomial σ ℤ) : mvp_100 (-P) = mvp_100 P := by
  simp [mvp_100, support_neg]

theorem absolute_size_rename_le {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) : mvp_100 (rename e P) ≤
    mvp_100 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_101 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, sum_nat_abs_coeff_monomial_2]

theorem bounded_rename_of_le {σ τ : Type} {g : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) :
    Bounded_1 g (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (absolute_size_rename_le e P).trans h.2⟩

theorem bounded_neg {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) : Bounded_1 g (-P) :=
  ⟨(totalDegree_neg P).le.trans h.1, (sum_nat_abs_coeff_neg P).le.trans h.2⟩

end bombieri_lang_height_bounds_1

end w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
