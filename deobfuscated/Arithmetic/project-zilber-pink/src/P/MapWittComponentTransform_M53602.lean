import P.FieldValuedPointCoordinateCondition_M08415

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
open Ari_102.Pri_101.PolynomialElimination_2 Ari_102.Pri_101.PolynomialElimination_2.PolynomialExpansion
  Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents MvPolynomial

namespace field_valued_point_coordinate_condition

theorem map_witt_frobenius {p : ℕ} [Fact p.Prime] {K A : Type} [CommRing K] [CommRing A] (f : K →+* A)
    (ξ : WittVector p K) :
    WittVector.map f (WittVector.frobenius ξ) = WittVector.frobenius (WittVector.map f ξ) := by
  ext k
  have hc : (WittVector.map f ξ).coeff = f ∘ ξ.coeff := funext fun j => WittVector.map_coeff _ _ _
  rw [WittVector.map_coeff, WittVector.coeff_frobenius, WittVector.coeff_frobenius, hc,
    aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, coe_eval₂Hom, coe_eval₂Hom, hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

theorem map_witt_component_transform {p : ℕ} [Fact p.Prime] {K A : Type} [CommRing K] [CommRing A] (f : K →+* A)
    (ξ : WittVector p K) (i : ℕ) :
    WittVector.map f (witt_component_transform p i ξ) = witt_component_transform p i (WittVector.map f ξ) :=
  Function.Semiconj.iterate_right (fun ξ => map_witt_frobenius f ξ) i ξ

variable {p : ℕ} [Fact p.Prime] {c : ℕ → ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S]

theorem witt_coordinate_mem (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ s ∈ N) (n : ℕ)
    (ξ : WittVector p K) : witt_coordinate_eval_1 c n (WittVector.map (algebraMap K S) ξ) ν ∈ N := by
  obtain ⟨g, -, hg⟩ := polynomial_relation_of_independent_subfamily h0 n ξ ν
  exact hg ▸ aeval_mem_of_integral_coeffs h g

theorem witt_coordinate_sub_one_mem (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ (s + 1) ∈ N) (n : ℕ)
    (ξ : WittVector p K) : witt_coordinate_eval_1 c n (WittVector.map (algebraMap K S) ξ) ν - 1 ∈ N := by
  obtain ⟨g, hg0, hg⟩ := polynomial_relation_of_independent_subfamily h0 n ξ ν
  exact hg ▸ aeval_sub_one_mem h hg0

end field_valued_point_coordinate_condition

open field_valued_point_coordinate_condition in
theorem combined_theta_values (h : polynomial_atlas_condition_14) : field_valued_point_coordinate_condition := by
  intro p _ ι _ _ dep c K _ _ A _ _ F D n M ν g hb hc y
  have hp0 : (p : A) = 0 := char_cast_eq_zero K
  have height_linear_forms_le : ∀ w w' : RelationTerm dep → ℕ, (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) →
      (p : ℝ) ≤ ∑ β, ((w + w') β : ℝ) / (p : ℝ) ^ (D + β.1.2) := fun w w' hw =>
    hw.trans (Finset.sum_le_sum fun β _ => by gcongr; exact Nat.le_add_right _ _)
  have htop : ∀ l i, ν l i ∈ F.G fun _ => True := fun l i => F.mono (fun _ _ => trivial) (g.mem l i)
  set e : ι → ℕ → A := fun l i =>
    witt_coordinate_eval_1 c (dep l) (WittVector.map (algebraMap K A) (witt_component_transform p i (y l))) (ν l i) with he
  have h1 : ∏ β : RelationTerm dep, e β.1.1 (dep β.1.1 - 1 - β.1.2) = ∏ l, ∏ i ∈ Finset.range (dep l), e l i := by
    rw [PolynomialExponents.relation_term_prod_reindex fun l k => e l (dep l - 1 - k)]
    exact Finset.prod_congr rfl fun l _ => Finset.prod_range_reflect _ _
  have h2 : ev A dep (WittCoordinateLift.map (algebraMap K A) y) (exists_galois_equivariant_injection p c D n) =
      (∏ l, ∏ i ∈ Finset.range (dep l), e l i) * ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i := by
    rw [g.eq, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_range_mul_prod_Ico _ (g.le l), map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h p dep c A hp0 _ l i, he]
    exact congrArg (fun ξ => witt_coordinate_eval_1 c (dep l) ξ (ν l i)) (map_witt_component_transform _ (y l) i).symm
  have h3 : ∏ l, ∏ i ∈ Finset.range (dep l), e l i ∈ F.G fun _ => True :=
    F.prod_mem_universal_filtration _ fun l _ => F.prod_mem_universal_filtration _ fun i _ =>
      witt_coordinate_mem hc.zero (F.pow_mem_unrestricted (htop l i)) _ _
  have h4 : ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i - 1 ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    refine F.prod_sub_one_mem height_linear_forms_le _ fun l _ => F.prod_sub_one_mem height_linear_forms_le _ fun i hi => ?_
    refine witt_coordinate_sub_one_mem hc.zero (fun s => ?_) _ _
    rw [pow_succ']
    refine F.mul ?_ (g.mem l i) (F.pow_mem_unrestricted (htop l i) s)
    rintro _ w' ⟨s, hs, rfl⟩ -
    exact height_linear_forms_le _ _ (hs.log_sum_le_weighted_fibre_sum (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Finset.mem_Ico.1 hi).1) D)
  rw [h2, h1, ← neg_mem_iff, neg_sub, ← mul_sub_one, mul_comm]
  exact F.mul (fun w w' hw _ => height_linear_forms_le w w' hw) h4 h3

end w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
