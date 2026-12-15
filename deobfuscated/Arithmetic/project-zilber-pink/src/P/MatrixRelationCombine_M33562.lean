import P.HeightGrowthBoundsMono_M77963
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.IntegerMatrix
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.fib_100 PolynomialMethods PolynomialMethods.K
open PolynomialMethods.multivariate_polynomial_condition_29 (height_growth_bounds_mono_1 weight_condition_mono)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : IsHypersurfacePresentation}
theorem matrix_relation_combine (k) : ad D.L ℤ (Pi.single k 1) = D.L.c k := by
  simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]; rfl
theorem abs_ad_single_le {κ : Type} [DecidableEq κ] (s : HeightGrowthBounds D R) {f : Fin D.n → κ} (i : f.Injective) (k p q) :
    |ad D.L ℤ ((Pi.single k 1 : κ → ℤ) ∘ f) p q| ≤ R := by
  obtain ⟨l, rfl⟩ | n := em (∃ l, f l = k)
  · rw [show (Pi.single (f l) 1 : κ → ℤ) ∘ f = Pi.single l 1 from funext fun j => by simp [Pi.single_apply, i.eq_iff], matrix_relation_combine]
    exact s.2.1.2 l p q
  · rw [show (Pi.single k 1 : κ → ℤ) ∘ f = 0 from funext fun j => by simp [not_exists.1 n j], ad_zero_2]
    exact Int.natCast_nonneg R
theorem height_bounds_add {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : analytic_polynomial_principle e) (a : HeightGrowthBounds D R) (b : HeightGrowthBounds D' R) : HeightGrowthBounds E (R + R) := by
  have l := Nat.le_add_right R R
  refine ⟨a.1.trans l, ⟨le_trans (by simpa using (Fintype.card_congr e).ge) (add_le_add a.2.1.1 b.2.1.1), fun k p q => ?_⟩, fun y => ?_⟩
  · have := h.1 ℤ ((Pi.single k 1 : _ → ℤ) ∘ e ∘ .inl) ((Pi.single k 1 : _ → ℤ) ∘ e ∘ .inr)
    rw [show thi_100 e _ _ = (Pi.single k 1 : _ → ℤ) from funext (e.surjective.forall.2 (by rintro (i | i) <;> simp [thi_100]))] at this
    rw [← matrix_relation_combine, this]
    have u := abs_ad_single_le (height_growth_bounds_mono_1 a l) (e.injective.comp Sum.inl_injective) k
    have v := abs_ad_single_le (height_growth_bounds_mono_1 b l) (e.injective.comp Sum.inr_injective) k
    obtain ⟨p | p, rfl⟩ := e.surjective p <;> obtain ⟨q | q, rfl⟩ := e.surjective q <;>
      simp only [fib_100.block_diagonal_adjoint, reindex_apply, submatrix_apply, e.symm_apply_apply]
    exacts [u p q, Int.natCast_nonneg _, Int.natCast_nonneg _, v p q]
  · change is_dependent_over_set _ (E.y₀ y.1)
    rw [h.2.2, thi_100, Function.comp_apply]
    obtain i | i := e.symm y.1
    exacts [weight_condition_mono a.2.2 l (i, ()), weight_condition_mono b.2.2 l (i, ())]
end ArithmeticAlgebra.IntegerMatrix
