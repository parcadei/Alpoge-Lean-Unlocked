import P.FieldValuedPointCoordinateCondition_M08415

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
open Ari_102.Pri_101.PolynomialElimination_2 Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents MvPolynomial

namespace polynomial_multiplicity_condition_3

variable {p : ℕ} [Fact p.Prime]

theorem witt_component_transform_int_cast {S : Type} [CommRing S] (i : ℕ) (z : ℤ) :
    witt_component_transform p i (z : WittVector p S) = z :=
  Function.iterate_fixed (map_intCast _ z) i

theorem relation_term_bound_1 {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A E : Type} [Field K] [CommRing A]
    [Algebra K A] [Ring E] [Algebra K E] {t : Mat_100 (relation_term_degree dep) →₀ E} {f : A →ₐ[K] E} {n : RelationTerm dep → ℕ → A} {M : ℕ}
    (h : ∀ x : WittCoordinateLift p (RelationTerm dep) K, val t x =
      f (∏ β, ∏ i ∈ Finset.range M, witt_coordinate_eval_1 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (witt_component_transform p i (x β))) (n β i)))
    (z : RelationTerm dep → ℤ) :
    val t (integer_witt_lift p K z) = f (∏ β, ∏ i ∈ Finset.range M, witt_coordinate_eval_1 c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  rw [h]
  refine congrArg f (Finset.prod_congr rfl fun β _ => Finset.prod_congr rfl fun i _ => ?_)
  rw [integer_witt_lift, witt_component_transform_int_cast, map_intCast]

theorem residue_character_reindex {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (ν : ι → ℕ → A) (y : WittCoordinateLift p ι K) :
    aeval (fun β : RelationTerm dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (residue_character dep c K y) =
      ∏ β : RelationTerm dep, witt_coordinate_eval_1 c (dep β.1.1)
        (WittVector.map (algebraMap K A) (witt_component_transform p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
        (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
  rw [residue_character, map_prod]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← RingHom.coe_coe, map_witt_coordinate_eval_1, RingHom.coe_coe, aeval_X]
  congr 1
  ext k
  simp [WittVector.map_coeff]

end polynomial_multiplicity_condition_3

open polynomial_multiplicity_condition_3 in
theorem multiplicity_of_vanishing (h1 : polynomial_nonvanishing_condition) (h2 : witt_relation_value_mem_filtration) (h3 : witt_relation_value_product_formula) (h4 : polynomial_vanishing_condition_2) (h5 : field_valued_point_coordinate_condition) :
    polynomial_multiplicity_condition_3 := by
  intro p _ ι _ _ dep K _ _ _ _ c hc E _ _ D t ht h_loc_11894
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, com_102⟩ := ht.exists_periodic_model
  obtain ⟨n, M, h, hM, h_loc_6459⟩ := h1 p dep c K A E D t ht f T hc h_loc_11894 hf hT hcoeff com_102
  obtain ⟨M', ν, g⟩ := h.exists_filtered_nilpotent_system hc
  refine ⟨_, _, filtered_nilpotent_change_bound hc h g hM (relation_term_bound_1 h_loc_6459), fun x y hxy => ?_⟩
  have hR : AdditiveRelation fun u w : RelationTerm dep → ℕ => ∀ β, w β ≤ u β :=
    ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
  refine ⟨f (∏ β, witt_relation_value c D n β (x β)), (cutoff_preimage_membership ht).1 ?_, ?_⟩
  · have := (pro_100 ht f).prod_mem_both_filtrations hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
      (x := fun β => witt_relation_value c D n β (x β)) fun β _ => (pro_100 ht f).mono (fun w hw γ => by
        by_cases e : γ = β
        · simpa [e] using hw.1
        · simp [hw.2 γ e]) (h2 p dep c K A (pro_100 ht f) D n h hc β (x β))
    rwa [Finset.univ_sum_single fun β : RelationTerm dep => 2 * p ^ (D + β.1.2)] at this
  · rw [AlgHom.comp_apply, residue_character_reindex, h_loc_6459, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun β _ => h3 p dep c K A (pro_100 ht f) D n h hc β (x β) M (hM β),
      ← h4 p dep c K A (pro_100 ht f) D n h hc y x hxy, ← map_sub]
    exact (cutoff_preimage_membership ht).1 (h5 p dep c K A (pro_100 ht f) D n M' ν g h hc y)

end w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
