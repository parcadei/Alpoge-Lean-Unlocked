import P.DerivationEmbeddingInvariance_M42459
import P.HomogeneousIdealVanishesSmul_M74524
import P.AnalyticActionHypotheses_M12672
import P.AnalyticOnNhdOfDifferentiableOn_M11525
set_option autoImplicit false

noncomputable section
open MvPolynomial

theorem CanonicalHeights_1.P.power_series_map_of_derivations (exists_nonzero_specialization_factor : CanonicalHeights_1.valuative_field_condition_2) : CanonicalHeights_1.general_type_finite_sup_condition := by
  intro E I I' J _ _ _ _ _ _ e α β f C ha hb eva_108 hf hC hcov
  let γ : E → I ⊕ I' → ℂ := fun z => Sum.elim (α z) (β z)
  have hγ : ∀ z, γ z ≠ 0 := fun z h => (eva_108 z).1 (funext fun i => congrFun h (Sum.inl i))
  have hcs : ComplexArithmetic.K.AnalyticFamilyOnDomain (J := Unit) (ι := fun _ => J) Set.univ (fun _ => f) :=
    { isOpen := hf.isOpen
      conn := hf.conn
      ana_103 := fun _ => hf.ana_103
      ne := fun u hu _ => hf.ne u hu
      exists_finite_valuation_cover_2 := by
        obtain ⟨K, h1, h2, h3⟩ := hf.exists_finite_valuation_cover_2
        refine ⟨K, h1, h2, fun u hu => ?_⟩
        obtain ⟨k, hk, c, hc⟩ := h3 u hu
        exact ⟨k, hk, fun _ => ⟨c, hc⟩⟩
      scalar_eq_zero_of_tangent_relation := fun u hu t ht => by
        obtain ⟨c, hc⟩ := ht ()
        exact hf.scalar_eq_zero_of_tangent_relation u hu t c hc }
  obtain ⟨S₀, h_loc_5334⟩ := ComplexArithmetic.K.AnalyticFamilyOnDomain.uniform_bound_of_compact_cover (J := Unit) (ι := fun _ => I ⊕ I') (f := fun _ => γ) hcs
    (fun _ => ComplexArithmetic.K.analytic_on_nhd_of_differentiable_on_1 isOpen_univ (CanonicalHeights_1.P.separates_subsets.differentiable_sum_elim ha hb).differentiableOn)
    (fun u _ _ => hγ u) ⟨C, hC, Set.subset_univ _, fun u _ => by
      obtain ⟨w, hw, c, c', h1, h2, h3⟩ := hcov u
      refine ⟨w, hw, fun _ => ⟨c, funext fun i => ?_⟩, fun _ => ⟨c', h3⟩⟩
      rcases i with i | i
      · exact congrFun h1 i
      · exact congrFun h2 i⟩
  obtain ⟨B, hB⟩ := exists_nonzero_specialization_factor I I' e {P | (∃ n, P.IsHomogeneous n) ∧ ∀ z, eval (γ z) P = 0} (fun P hP => hP.1) (by
    intro y hy h0
    by_contra hy0
    have hm : ComplexArithmetic.K.satisfies_polynomial_system (J := Unit) (ι := fun _ => I ⊕ I') (RingHom.id ℂ) S₀ (fun _ => y) := by
      intro c m hm
      refine (CanonicalHeights_1.P.separates_subsets.eval_unit_sigma_product m c y).trans ?_
      refine CanonicalHeights_1.P.separates_subsets.vanishing_on_scaled_closure γ y (fun P h1 h2 => hy P ⟨h1, h2⟩) _ (fun z c' => ?_) _
      have h1 := (h_loc_5334 (fun _ => γ z) (fun _ => hγ z)).2
        ⟨z, Set.mem_univ _, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun _ => c') m hm
      exact (CanonicalHeights_1.P.separates_subsets.eval_unit_sigma_product m (fun _ => c') (γ z)).symm.trans h1
    obtain ⟨u, -, hu⟩ := (h_loc_5334 (fun _ => y) (fun _ => hy0)).1 hm
    obtain ⟨c, hc⟩ := hu ()
    have hc' : y = c • γ u := hc
    have hc0 : c ≠ 0 := fun h => hy0 (by rw [hc', h, zero_smul])
    rcases h0 with h0 | h0
    · refine (eva_108 u).1 (funext fun i => ?_)
      have h1 : y (Sum.inl i) = 0 := congrFun h0 i
      have h2 : y (Sum.inl i) = c * α u i := congrFun hc' (Sum.inl i)
      exact (mul_eq_zero.1 (h2.symm.trans h1)).resolve_left hc0
    · refine (eva_108 u).2 (funext fun i => ?_)
      have h1 : y (Sum.inr i) = 0 := congrFun h0 i
      have h2 : y (Sum.inr i) = c * β u i := congrFun hc' (Sum.inr i)
      exact (mul_eq_zero.1 (h2.symm.trans h1)).resolve_left hc0)
  refine ⟨B, fun z a b s t h1 h2 => hB a b s t ?_ fun P hP => ?_⟩
  · rw [← h1]
    exact (eva_108 z).1
  · rw [← h1, ← h2]
    exact hP.2 z
