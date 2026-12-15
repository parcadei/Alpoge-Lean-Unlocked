module
public import P.FieldLinearIndependence_M48117
public import P.ExistsIntegralPolynomialRelation_M32706
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open IntermediateField Polynomial

namespace independent_triple_valuation_condition

theorem directional_valuation_bound_of_top (h₁ : integral_field_extension_condition) (h₂ : intermediate_field_integrality_1) : independent_triple_valuation_condition := by
  intro k F E Ω _ _ _ _ _ _ _ _ _ _ a g T hsep hind n x hx
  haveI := hsep
  set K₀ : IntermediateField k F := adjoin k (Set.range T) with hK₀
  set t : Fin g → Ω := a ∘ T with ht
  set K : IntermediateField k Ω := adjoin k (Set.range t) with hK
  have is_unit_of_matrix_base_change : K₀.map a = K := by
    rw [hK₀, hK, IntermediateField.adjoin_map, ← Set.range_comp]
  let ψ : K₀ ≃ₐ[k] K := (IntermediateField.equivMap K₀ a).trans (IntermediateField.equivOfEq is_unit_of_matrix_base_change)
  have hψ : ∀ y : K₀, ((ψ y : K) : Ω) = a y := fun y => rfl
  have hint : ∀ y : F, IsIntegral K₀ y := Algebra.IsSeparable.isIntegral K₀
  let F' : IntermediateField K₀ F := adjoin K₀ (Set.range x)
  haveI : FiniteDimensional K₀ F' := IntermediateField.finiteDimensional_adjoin (fun y _ => hint y)
  haveI : Algebra.IsSeparable K₀ F' := Algebra.isSeparable_tower_bot_of_isSeparable K₀ F' F
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K₀ F'
  set θ : F := (α : F) with h_arg_9025
  have h_loc_6906 : ∀ i, x i ∈ K₀⟮θ⟯ := by
    intro i
    have h1 : x i ∈ F' := IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩
    have h2 : (⟨x i, h1⟩ : F') ∈ K₀⟮α⟯ := by rw [hα]; trivial
    have h3 : (K₀⟮α⟯).map F'.val = K₀⟮θ⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
    rw [← h3, ← SetLike.mem_coe, IntermediateField.coe_map]
    exact ⟨_, h2, rfl⟩
  have hθ : IsIntegral K₀ θ := hint θ
  let pb := IntermediateField.adjoin.powerBasis hθ
  have hdim : pb.dim = (minpoly K₀ θ).natDegree := IntermediateField.adjoin.powerBasis_dim hθ
  let rep : Fin n → Fin pb.dim → K₀ := fun i => pb.basis.repr ⟨x i, h_loc_6906 i⟩
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ i, x i = ∑ j, (rep i j : F) * θ ^ (j : ℕ) := by
    intro i
    have := congrArg (fun y : K₀⟮θ⟯ => (y : F)) (pb.basis.sum_repr ⟨x i, h_loc_6906 i⟩)
    simp only [pb.basis_eq_pow, IntermediateField.adjoin.powerBasis_gen, IntermediateField.coe_sum,
      IntermediateField.coe_smul, IntermediateField.coe_pow, IntermediateField.AdjoinSimple.coe_gen,
      Algebra.smul_def, IntermediateField.algebraMap_apply] at this
    exact this.symm
  have h_loc_5376 : ∀ i, a (x i) = ∑ j, a (rep i j : F) * a θ ^ (j : ℕ) := by
    intro i; rw [parabolic_lie_automorphism_exp_of_nilpotent_ad i]; simp only [map_sum, map_mul, map_pow]
  have h_loc_1907 : ∀ y : Ω, y ∈ K → y ∈ adjoin E (Set.range t) := by
    intro y hy
    have : K ≤ (adjoin E (Set.range t)).restrictScalars k :=
      IntermediateField.adjoin_le_iff.mpr (fun z hz => IntermediateField.subset_adjoin E _ hz)
    exact this hy
  let M : IntermediateField K Ω :=
    (adjoin E (Set.range t)).toSubfield.toIntermediateField (fun y => h_loc_1907 _ y.2)
  have h_loc_21108 : ∀ p : K₀[X], aeval (a θ) (p.map (ψ : K₀ →+* K)) = a (aeval θ p) := by
    intro p
    have hc : (algebraMap K Ω).comp (ψ : K₀ →+* K) = (a : F →+* Ω).comp (algebraMap K₀ F) := by
      ext y; exact hψ y
    rw [aeval_def, aeval_def, eval₂_map, hc]
    exact (Polynomial.hom_eval₂ p (algebraMap K₀ F) (a : F →+* Ω) θ).symm
  have hf₀ : (minpoly K₀ θ).Monic := minpoly.monic hθ
  have scaled_root_bound : aeval (a θ) ((minpoly K₀ θ).map (ψ : K₀ →+* K)) = 0 := by
    rw [h_loc_21108, minpoly.aeval, map_zero]
  have h_integrable_37 : IsIntegral K (a θ) := ⟨_, hf₀.map _, by rwa [aeval_def] at scaled_root_bound⟩
  have h_loc_2930 : IsIntegral M (a θ) := h_integrable_37.tower_top
  have hdvd : minpoly M (a θ) ∣ ((minpoly K₀ θ).map (ψ : K₀ →+* K)).map (algebraMap K M) := by
    apply minpoly.dvd; rw [aeval_map_algebraMap, scaled_root_bound]
  have hlift := integralClosure.mem_lifts_of_monic_of_dvd_map M (hf₀.map _) (minpoly.monic h_loc_2930) hdvd
  have h_mem_220 : minpoly M (a θ) ∈ Polynomial.lifts (algebraMap K M) := by
    rw [Polynomial.lifts_iff_coeff_lifts] at hlift ⊢
    intro m
    obtain ⟨y, hy⟩ := hlift m
    have h_loc_2761 : IsIntegral K ((y : M) : Ω) := (y.2).map (IsScalarTower.toAlgHom K M Ω)
    have hlo_123 : ((y : M) : Ω) ∈ K := h₂ k E Ω g t hind _ (y : M).2 h_loc_2761
    exact ⟨⟨_, hlo_123⟩, by rw [← hy]; rfl⟩
  obtain ⟨q, h_loc_3965, h_loc_14663, h_monic_21⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic h_mem_220 (minpoly.monic h_loc_2930)
  have tan_101 : aeval (a θ) q = 0 := by
    rw [← aeval_map_algebraMap M, h_loc_3965, minpoly.aeval]
  have h_loc_2510 : (q.map (ψ.symm : K →+* K₀)).map (ψ : K₀ →+* K) = q := by
    rw [Polynomial.map_map]
    convert Polynomial.map_id
    ext y; simp
  have h_loc_19677 : aeval θ (q.map (ψ.symm : K →+* K₀)) = 0 := by
    have h := h_loc_21108 (q.map (ψ.symm : K →+* K₀))
    rw [h_loc_2510, tan_101] at h
    exact (a : F →+* Ω).injective (by simpa using h.symm)
  have h_loc_1130 : q.map (ψ.symm : K →+* K₀) ≠ 0 := (h_monic_21.map _).ne_zero
  have exists_weighted_homogeneous_monic_relation : pb.dim ≤ (minpoly M (a θ)).natDegree := by
    rw [hdim, ← h_loc_14663]
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K₀ θ h_loc_1130 h_loc_19677)
    rwa [Polynomial.natDegree_map] at this
  have ten_101 : LinearIndependent M (fun j : Fin pb.dim => a θ ^ (j : ℕ)) :=
    (linearIndependent_pow (K := M) (a θ)).comp (Fin.castLE exists_weighted_homogeneous_monic_relation) (Fin.castLE_injective exists_weighted_homogeneous_monic_relation)
  have hc : ∀ i j, a (rep i j : F) ∈ K := fun i j => by
    rw [← is_unit_of_matrix_base_change, ← SetLike.mem_coe, IntermediateField.coe_map]; exact ⟨_, (rep i j).2, rfl⟩
  have coefficient_linear_map_3 : LinearIndependent k (fun i j => a (rep i j : F)) := by
    rw [Fintype.linearIndependent_iff] at hx ⊢
    intro l hl
    apply hx l
    apply (a : F →+* Ω).injective
    have hj : ∀ j, ∑ i, l i • a (rep i j : F) = 0 := fun j => by
      simpa using congrFun hl j
    rw [map_zero]
    change a (∑ i, l i • x i) = 0
    simp only [map_sum, map_smul, h_loc_5376, Finset.smul_sum, ← smul_mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hj, zero_mul, Finset.sum_const_zero]
  rw [Fintype.linearIndependent_iff]
  intro e he
  have hmem : ∀ j, ∑ i, algebraMap E Ω (e i) * a (rep i j : F) ∈ M := fun j =>
    (adjoin E (Set.range t)).sum_mem fun i _ =>
      (adjoin E (Set.range t)).mul_mem ((adjoin E (Set.range t)).algebraMap_mem _) (h_loc_1907 _ (hc i j))
  have house_zero_2 := Fintype.linearIndependent_iff.mp ten_101 (fun j => ⟨_, hmem j⟩) (by
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    change ∑ j, (∑ i, algebraMap E Ω (e i) * a (rep i j : F)) * a θ ^ (j : ℕ) = 0
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← h_loc_5376]
    simpa [Algebra.smul_def] using he)
  have he0 := h₁ k E Ω g t hind n pb.dim _ hc coefficient_linear_map_3 e (fun j => by
    simpa using congrArg (fun m : M => (m : Ω)) (house_zero_2 j))
  intro i
  rw [he0]
  rfl

end independent_triple_valuation_condition

public theorem primitive_element_ring_property : ring_identity_condition := fun _ =>
  independent_triple_valuation_condition.directional_valuation_bound_of_top independent_triple_valuation_condition.field_linear_independence_1
    independent_triple_valuation_condition.intermediate_field_integrality_criterion

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
