import P.DistLeOfRareResidueError_M82773
import P.AevalPderivPolynomialAeval_M37481
set_option autoImplicit false
set_option maxSynthPendingDepth 3


namespace ValuedFieldExtensions_6
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

structure CompatibleThetaTower (S : DerivationEmbeddingInvariance base_field) (Ω : Type) [Field Ω] [Algebra base_field Ω] where
  w : ℕ → S.ι → Ω
  on : ∀ u, S.power_series_evaluation_condition (w u)
  app : ∀ u, S.cont_diff_at_complex_linear_apply (w (u + 1)) = w u
  hom : ∀ u, Hom (eval_eq_zero_of_mapped_theta_vanishing base_field (w u))
  alg : Algebra.IsAlgebraic (S.exists_bounded_conjugate_fields (w 0)) Ω
  Z : Finset Ω
  is_algebraic_over_frame : ∀ z ∈ Z, IsAlgebraic (adjoin base_field (exists_intermediate_field_with_indep_generators (w 0))) z
  t : ℕ
  prime_measure_estimate_pos : 0 < t
  trdeg : trdeg_of_independent_coordinate_polynomials base_field (exists_intermediate_field_with_indep_generators (w 0)) = t
  null : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → operator_compatibility {u | aeval (w u) P = 0}
  s : ℕ → Fin (t + 1) → Ω
  standard_monomial_mem_2 : ∀ u a, s u a ∈ Submodule.span base_field (Set.range (w u))
  exists_bounded_integral_lift : ∀ u i, IsIntegral (Algebra.adjoin base_field (Set.range (s u))) (w u i)
  D : ℕ → Fin (t + 1) → Derivation base_field Ω Ω
  dual : ∀ u a b, D u a (s u b) = if a = b then 1 else 0

namespace CompatibleThetaTower
variable {S : DerivationEmbeddingInvariance base_field} {Ω : Type} [Field Ω] [Algebra base_field Ω] (T : CompatibleThetaTower S Ω)
def Φ (u : ℕ) : IntermediateField base_field Ω := adjoin base_field (exists_intermediate_field_with_indep_generators (T.w u) ∪ T.Z)
def bilinear_indexed_matrix (u : ℕ) : IntermediateField base_field Ω := adjoin base_field (Set.range (T.w u) ∪ T.Z)
def div_zpow_mem_level (u : ℕ) (g : Ω) (m : ℤ) : Prop := g / T.s u 0 ^ m ∈ T.Φ u
def Int (u : ℕ) (g : Ω) : Prop := IsIntegral (Algebra.adjoin base_field (Set.range (T.s u))) g
def A (u n : ℕ) : Submodule base_field Ω := Submodule.span base_field {x | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ),
  (∀ p ∈ L, T.Int u p.2.1 ∧ T.div_zpow_mem_level u p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ n ∧
    (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (n : ℤ) ∧ x = (L.map fun p => aev_100 (T.D u) p.1 p.2.1).prod}
def FilteredValuationUnit (u β : ℕ) : Prop := ∃ c, ∀ n (a : (Fin T.t →₀ ℕ) →₀ Ω), (∀ α ∈ a.support, α.degree + c ≤ β * n) →
  (∀ g ∈ T.A u n, (a.sum fun α r => r * aev_100 (fun i => T.D u i.succ) α.toMultiset.toList g) = 0) → a = 0
structure CentralizerChartConditions (s : Set ℕ) (E : ℕ → IntermediateField base_field Ω) (m β : ℕ) : Prop where
  fil_101 : ¬ operator_compatibility s
  pos : 0 < m
  le : ∀ u ∈ s, E u ≤ T.Φ u
  tr : ∀ u ∈ s, trdeg_of_independent_coordinate_polynomials (E u) (exists_intermediate_field_with_indep_generators (T.w u)) = m
  closed : ∀ u ∈ s, ∀ a ∈ T.Φ u, IsAlgebraic (E u) a → a ∈ E u
  rank : ∀ u ∈ s, ∀ n, Module.rank (E u) (Submodule.span (E u) (T.A u n : Set Ω)) ≤ ((β * n + m).choose m : ℕ)
  mono : ∀ b, operator_compatibility {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}

theorem aeval_div_mul_pow_of_homogeneous {ι : Type} [Fintype ι] (P : MvPolynomial ι base_field) (d : ℕ)
    (hP : P.IsHomogeneous d) (y : ι → Ω) (c : Ω) (hc : c ≠ 0) :
    aeval (fun i => y i / c) P * c ^ d = aeval y P := by
  rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, coe_eval₂Hom, coe_eval₂Hom, eval₂_eq', eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, m i = d := by
    have := hP (mem_support_iff.mp hm)
    have h2 : m.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact this
    rw [← h2, Finsupp.degree_eq_sum]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  field_simp

theorem mv_polynomial_aeval_mem_intermediate_field_1 {ι : Type} (E : IntermediateField base_field Ω)
    (P : MvPolynomial ι base_field) (y : ι → Ω) (hy : ∀ i, y i ∈ E) : aeval y P ∈ E := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact E.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact E.mul_mem hp (hy i)

theorem potential_le_succ (u : ℕ) : T.Φ u ≤ T.Φ (u + 1) := by
  unfold Φ
  rw [adjoin_le_iff]
  rintro a (⟨i, j, rfl⟩ | ha)
  · set y := T.w (u + 1) with hy
    have hw : ∀ l, T.w u l = aeval y (S.F l) := fun l => by rw [← T.app u]; rfl
    by_cases hj : T.w u j = 0
    · rw [hj, _root_.div_zero]; exact zero_mem _
    obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by
      by_contra h
      push Not at h
      apply hj
      rw [hw j, show y = 0 from funext h, aeval_zero]
      have := (S.induced_element_map j).coeff_eq_zero (d := 0) (by have := S.two_le; simp; omega)
      rw [constantCoeff, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at *
      simp [this]
    have hmem : ∀ l, (fun l => y l / y k) l ∈ adjoin base_field (exists_intermediate_field_with_indep_generators y ∪ T.Z) :=
      fun l => subset_adjoin _ _ (Or.inl ⟨l, k, rfl⟩)
    rw [hw i, hw j, ← aeval_div_mul_pow_of_homogeneous (S.F i) S.d (S.induced_element_map i) y (y k) hk,
      ← aeval_div_mul_pow_of_homogeneous (S.F j) S.d (S.induced_element_map j) y (y k) hk,
      _root_.mul_div_mul_right _ _ (_root_.pow_ne_zero _ hk)]
    exact div_mem (mv_polynomial_aeval_mem_intermediate_field_1 _ _ _ hmem) (mv_polynomial_aeval_mem_intermediate_field_1 _ _ _ hmem)
  · exact subset_adjoin _ _ (Or.inr ha)

theorem bilinear_matrix_le_succ (u : ℕ) : T.bilinear_indexed_matrix u ≤ T.bilinear_indexed_matrix (u + 1) := by
  unfold bilinear_indexed_matrix
  rw [adjoin_le_iff]
  rintro a (⟨i, rfl⟩ | ha)
  · have hw : T.w u i = aeval (T.w (u + 1)) (S.F i) := by rw [← T.app u]; rfl
    rw [hw]
    exact mv_polynomial_aeval_mem_intermediate_field_1 _ _ _ fun l => subset_adjoin _           _ (Or.inl ⟨l, rfl⟩)
  · exact subset_adjoin _ _ (Or.inr ha)

theorem phi_mono {u u' : ℕ} (h : u ≤ u') : T.Φ u ≤ T.Φ u' :=
  Nat.le_induction le_rfl (fun n _ ih => ih.trans (T.potential_le_succ n)) u' h
theorem bilinear_indexed_matrix_mono {u u' : ℕ} (h : u ≤ u') : T.bilinear_indexed_matrix u ≤ T.bilinear_indexed_matrix u' :=
  Nat.le_induction le_rfl (fun n _ ih => ih.trans (T.bilinear_matrix_le_succ n)) u' h
theorem phi_le_bilinear_matrix (u : ℕ) : T.Φ u ≤ T.bilinear_indexed_matrix u := by
  unfold Φ bilinear_indexed_matrix
  rw [adjoin_le_iff]
  rintro a (⟨i, j, rfl⟩ | ha)
  · exact div_mem (subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)) (subset_adjoin _ _ (Or.inl ⟨j, rfl⟩))
  · exact subset_adjoin _ _ (Or.inr ha)
theorem section_mem_indexed_family (u a) : T.s u a ∈ T.bilinear_indexed_matrix u := by
  have h : Submodule.span base_field (Set.range (T.w u)) ≤ (T.bilinear_indexed_matrix u).toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
  exact h (T.standard_monomial_mem_2 u a)
def lower_block_projection_1 (u : ℕ) (a : Fin (T.t + 1)) : T.bilinear_indexed_matrix u := ⟨T.s u a, T.section_mem_indexed_family u a⟩
def coefficient_degree_condition (u : ℕ) (v : Place_1 base_field (T.bilinear_indexed_matrix u)) : Prop := place_condition (T.lower_block_projection_1 u) v ∧ ∃ a : T.bilinear_indexed_matrix u, (a : Ω) ∈ T.Φ u ∧ v.valuation_pow_degree_le_of_total_degree_le a ≠ 0
def Num_100 (u J e₀ θ : ℕ) (v : Place_1 base_field (T.bilinear_indexed_matrix u)) : Prop := T.coefficient_degree_condition u v ∧
  (∀ n (g : T.bilinear_indexed_matrix u), (g : Ω) ∈ T.A u n → v.domain_vector_condition g (-(θ * n : ℕ))) ∧
  ∃ (s : Finset (Place_1 base_field (T.bilinear_indexed_matrix (u + J)))) (e f : Place_1 base_field (T.bilinear_indexed_matrix (u + J)) → ℕ),
    (∀ w ∈ s, compatible_field_maps (inclusion (T.bilinear_indexed_matrix_mono (Nat.le_add_right u J))) w v (e w) ∧ 2 ≤ e w ∧ e w ≤ e₀ ∧
      ∃ ψ : BasedComparisonFamily v →ₐ[base_field] BasedComparisonFamily w, (∀ a, ψ (dist_le_of_rare_residue_error v a) = dist_le_of_rare_residue_error w (inclusion (T.bilinear_indexed_matrix_mono (Nat.le_add_right u J)) a)) ∧
        exi_111 ψ = f w) ∧ (T.bilinear_indexed_matrix u).relfinrank (T.bilinear_indexed_matrix (u + J)) ≤ e₀ * ∑ w ∈ s, e w * f w
def valuation_bound_with_constant (c : ℕ) : Prop := ∀ (u n q : ℕ) (a : Finset Ω) (g : Ω) (m : ℤ), (∀ x ∈ a, x ∈ T.A u n) → 0 < n → 0 < q → g ≠ 0 →
  T.div_zpow_mem_level u g m → ¬ ∀ O : ValuationSubring Ω, Over base_field O →
    O.valuation g * sup_coordinate_valuation O (T.s u) ^ (c * n * q) ≤ a.sup O.valuation ^ q
end CompatibleThetaTower

end
end ValuedFieldExtensions_6
