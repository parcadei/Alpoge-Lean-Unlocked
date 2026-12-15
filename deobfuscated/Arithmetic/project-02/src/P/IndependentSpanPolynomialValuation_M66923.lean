import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem independent_span_polynomial_valuation : root_lifting_condition := by
  intro hC hK k F _ _ _ _ X hg Q
  have hfac : ∀ s, Q.ι s = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Q.Φ Q.G) Q.j
      (LinearMap.rTensor F Q.i.toLinearMap s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u q => simp [FrameFields.tensor_embedding_apply]
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  have h_inj_57 : Function.Injective Q.i.toLinearMap := Q.i.toRingHom.injective
  have exists_log_height_bound_of_monic := Module.Flat.rTensor_preserves_injective_linearMap (M := F) Q.i.toLinearMap h_inj_57
  have hinj : Function.Injective Q.ι := fun s t h => exists_log_height_bound_of_monic (Q.inj (by rw [← hfac, ← hfac]; exact h))
  have h_lt_840 : ∀ n : ℤ, ∀ q ∈ X.R n 0, Q.j q ∈ Q.Y.R n 0 := by
    intro n q hq
    have hq' : q ∈ galois_double_theta_translate k (n • X.K + 0) := hq
    have h1 := (hC.algebraic_extension_condition_1 k F _ _).1 hq'
    show Q.j q ∈ galois_double_theta_translate Q.Φ (n • Q.Y.K + 0)
    refine (hC.algebraic_extension_condition_1 Q.Φ Q.G _ _).2 fun P' => ?_
    rcases Q.exists_finsupp_finite_place_exponents P' with ⟨P, hP⟩ | h_loc_6271
    · have hKP := ((hK k F X hg Q).1 P' P hP).1
      have := h1 P
      simp only [Finsupp.smul_apply, add_zero,
        smul_eq_mul, hKP] at this ⊢
      by_cases tan_101 : q = 0
      · left; rw [tan_101, map_zero]
      · right
        rw [hP q]
        exact this.resolve_left tan_101
    · have hK0 := ((hK k F X hg Q).2 P' h_loc_6271).1
      simp only [Finsupp.smul_apply, add_zero,
        smul_eq_mul, hK0, mul_zero, neg_zero]
      exact h_loc_6271 q
  refine ⟨hinj, fun n s hs => ?_, fun n hn => ?_⟩
  · refine box_induction (p := fun s => Q.ι s ∈ Q.Y.R n 0) (fun u _ q hq => ?_) (fun s t h1 h2 => ?_) hs
    · rw [FrameFields.tensor_embedding_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (h_lt_840 n q hq)
    · rw [map_add]
      exact Submodule.add_mem _ h1 h2
  · have hW : FiniteDimensional k (X.R n 0) := hC.field_algebra_condition_18 k F _
    set auxiliary_coefficient_bound := Module.finBasis k (X.R n 0) with h_loc_25122
    set v : Fin (finrank k (X.R n 0)) → F := fun l => (auxiliary_coefficient_bound l : F) with h_arg_12360
    have wed_100 : LinearIndependent k v := auxiliary_coefficient_bound.linearIndependent.map' (X.R n 0).subtype (Submodule.ker_subtype _)
    have hind : LinearIndependent Q.Φ (fun l => Q.j (v l)) := by
      rw [Fintype.linearIndependent_iff]
      intro g h_ne_zero_105 l
      have h1 := Module.Flat.linearIndependent_one_tmul (S := Q.Φ) wed_100
      rw [Fintype.linearIndependent_iff] at h1
      refine h1 g ?_ l
      apply Q.inj
      rw [map_zero, ← h_ne_zero_105, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.TensorProduct.productMap_apply_tmul,
        IsScalarTower.coe_toAlgHom', Algebra.smul_def]
    have hlo_136 : Submodule.span Q.Φ (Q.j '' X.R n 0) = Submodule.span Q.Φ (Set.range fun l => Q.j (v l)) := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
      · rintro _ ⟨q, hq, rfl⟩
        have e1 := congrArg Subtype.val (auxiliary_coefficient_bound.sum_repr ⟨q, hq⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at e1
        rw [← e1, map_sum]
        refine Submodule.sum_mem _ fun l _ => ?_
        rw [map_smul]
        exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      · rintro _ ⟨l, rfl⟩
        exact ⟨v l, (auxiliary_coefficient_bound l).2, rfl⟩
    have hfr : finrank Q.Φ (Submodule.span Q.Φ (Set.range fun l => Q.j (v l))) = finrank k (X.R n 0) := by
      rw [finrank_span_eq_card hind, Fintype.card_fin]
    have hle : Submodule.span Q.Φ (Q.j '' X.R n 0) ≤ Q.Y.R n 0 :=
      Submodule.span_le.2 (by rintro _ ⟨q, hq, rfl⟩; exact h_lt_840 n q hq)
    have h_finite_23 : FiniteDimensional Q.Φ (Q.Y.R n 0) := hC.field_algebra_condition_18 Q.Φ Q.G _
    have h_ne_zero_105 : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry k F := by exact_mod_cast hg
    have hnz : (2 : ℤ) ≤ n := hn
    have d1 : (n • Q.Y.K + 0).finrank_adjoin_le_card_of_galois_labels = n * (2 * prime_matrix_condition_of_siegel_geometry k F - 2) := by
      rw [add_zero, galois_rank_mul, hC.algebraic_extension_condition_2 Q.Φ Q.G Q.Y, Q.integral_basis_comparison]
    have d2 : (n • X.K + 0).finrank_adjoin_le_card_of_galois_labels = n * (2 * prime_matrix_condition_of_siegel_geometry k F - 2) := by
      rw [add_zero, galois_rank_mul, hC.algebraic_extension_condition_2 k F X]
    have h1 : (finrank Q.Φ (Q.Y.R n 0) : ℤ) = n * (2 * prime_matrix_condition_of_siegel_geometry k F - 2) + 1 - prime_matrix_condition_of_siegel_geometry k F := by
      have := hC.field_algebra_condition_16 Q.Φ Q.G (n • Q.Y.K + 0) (by rw [d1, Q.integral_basis_comparison]; nlinarith)
      rw [d1, Q.integral_basis_comparison] at this
      exact this
    have h2 : (finrank k (X.R n 0) : ℤ) = n * (2 * prime_matrix_condition_of_siegel_geometry k F - 2) + 1 - prime_matrix_condition_of_siegel_geometry k F := by
      have := hC.field_algebra_condition_16 k F (n • X.K + 0) (by rw [d2]; nlinarith)
      rw [d2] at this
      exact this
    refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
    rw [hlo_136, hfr]
    have : (finrank Q.Φ (Q.Y.R n 0) : ℤ) = finrank k (X.R n 0) := by rw [h1, h2]
    exact_mod_cast this.le

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
