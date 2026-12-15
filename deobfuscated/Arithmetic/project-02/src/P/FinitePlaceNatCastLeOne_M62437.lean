import P.ModelLiftingPrinciples_M73727

noncomputable section

open NumberField Module Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
open DenseRationalPlaceSystem

theorem monic_eq_prod_linear_of_splits {K : Type} [Field K] {f : K[X]} (hm : f.Monic) (hs : f.Splits) {d : ℕ}
    (hd : f.natDegree = d) : ∃ α : Fin d → K, f = ∏ i, (X - C (α i)) := by
  have hlen : f.roots.toList.length = d := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots, hd]
  subst hlen
  refine ⟨fun i => f.roots.toList[(i : ℕ)], ?_⟩
  rw [Fin.prod_univ_fun_getElem f.roots.toList fun a => X - C a, ← Multiset.prod_coe, ← Multiset.map_coe,
    Multiset.coe_toList]
  exact hs.eq_prod_roots_of_monic hm

theorem root_family_of_factorization {R K : Type} [CommRing R] [Field K] [Algebra R K] {f : R[X]} (hm : f.Monic) {d : ℕ}
    {α : Fin d → K} (h : f.map (algebraMap R K) = ∏ i, (X - C (α i))) : is_root_family f α := by
  rw [is_root_family, hm.leadingCoeff, map_one, C_1, one_mul, h]

theorem map_101 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (u : R) :
    (theta_coordinate_products n u).map φ = theta_coordinate_products n (φ u) := by
  simp [theta_coordinate_products, Polynomial.map_pow]

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_nat_cast_le_one (w : FinitePlace F) (k : ℕ) : w k ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (f := w) (apply_nonneg w 1 |>.trans' (map_zero w).le) (map_one w) w.add_le

theorem finite_place_mul_two_pow_eq_one (w : FinitePlace F) (n j : ℕ) (h : w (2 * n : ℕ) = 1) : w (n * 2 ^ j) = 1 := by
  have h₁ := finite_place_nat_cast_le_one w 2
  have h₂ := finite_place_nat_cast_le_one w n
  rw [Nat.cast_mul, map_mul] at h
  have h₃ : w (2 : ℕ) = 1 := by nlinarith [apply_nonneg w ((2 : ℕ) : F), apply_nonneg w (n : F)]
  rw [h₃, one_mul] at h
  rw [Nat.cast_ofNat] at h₃
  rw [map_mul, map_pow, h, h₃, one_pow, one_mul]

end w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
