import P.WeightedNormMulLe_M60893

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem paired_coordinate_scalar_extension {R : Type} [CommRing R] {k : ℕ} {φ f : R⸨X⸩} (hφ : laurent_series_condition k φ) (hf : laurent_series_condition (k + 1) f) :
    ∃ e : PairedCoordinateIndices k → R, ∀ (ρ : R →+* ℂ) (A : Subalgebra ℂ ℂ⸨X⸩) (φ' f' : A) (c : PairedCoordinateIndices k → ℂ), φ'.1 = φ.map ρ →
      f'.1 = f.map ρ → alg_hom_eq_of_separable_pow c φ' f' = 0 → c = ρ ∘ e := by
  obtain ⟨e, he⟩ := exists_smul_sum_kill_coeff (s := Finset.univ) paired_coordinate_encoding_injective.injOn
    (fun p _ => laurent_condition_monomial hφ hf p) (f ^ k - φ ^ (k + 1))
  refine ⟨e, fun ρ A φ' f' c h₁ h₂ h₃ => funext fun p => (sub_eq_zero.1 ?_).symm⟩
  have h₄ := (paired_coordinate_expansion c φ' f').symm.trans (congrArg Subtype.val h₃)
  rw [h₁, h₂] at h₄
  refine coeff_eq_zero_of_weight_gt (s := Finset.univ) (m := -1) (c := fun p => (ρ ∘ e) p - c p) paired_coordinate_encoding_injective.injOn
    (fun p _ => laurent_condition_monomial (hφ.map ρ) (hf.map ρ) p) (fun q hq _ => ?_) p (Finset.mem_univ p) (by omega)
  have h₅ : ∑ j : PairedCoordinateIndices k, ((ρ ∘ e) j - c j) • (φ.map ρ ^ (j.1.1 : ℕ) * f.map ρ ^ (j.1.2 : ℕ)) =
      map_cell_measure ρ (f ^ k - φ ^ (k + 1) + ∑ j : PairedCoordinateIndices k, e j • (φ ^ (j.1.1 : ℕ) * f ^ (j.1.2 : ℕ))) := by
    simp only [map_add, map_sub, map_sum, map_cell_measure_smul, map_mul, map_pow, sub_smul, Finset.sum_sub_distrib,
      Function.comp_apply]
    simp only [map_laurent_series_eq]
    rw [eq_neg_of_add_eq_zero_left h₄]
    abel
  rw [h₅, map_laurent_series_eq, HahnSeries.map_coeff, he q hq, map_zero]

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
