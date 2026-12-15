module
public import P.UltrafilterBoxFamily_M11172
public import P.SpecializationComparison_M44924

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace archimedean_bound_of_growth_duality
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

private theorem finite_derivation_apply {n : ℕ} (f : Fin n → Derivation k K K) (y : K) :
    (∑ j, f j) y = ∑ j, f j y :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation k K K => D y) fun _ _ => rfl) f Finset.univ

private theorem function_field_specialization {n : ℕ} (a : Fin ω.g) (c : Fin n → K) (D : Fin n → Derivation k K K) :
    ω.value_1 a o ξ ⇑(∑ s, c s • D s) = ∑ s, c s * ω.value_1 a o ξ ⇑(D s) := by
  simp only [HomogeneousCoefficientSystem.value_1, finite_derivation_apply, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => by ring

theorem exists_separating_coordinate_frame (Φ₀ : ω.GeneratingPointData o ξ) :
    ∃ (Φ : ω.GeneratingPointData o ξ) (a : Fin Φ.n → Fin ω.g), ∀ i j, Φ.e i (a j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨m, e', σ, hmem, h_loc_19121, hrep⟩ := IntegralExtensions_2.exists_laurent_spanning_family (Submodule.span k (Set.range Φ₀.e))
  choose β hβ using fun s => (Submodule.mem_span_range_iff_exists_fun k).mp (hmem s)
  have hγ : ∀ i j, ∑ s, Φ₀.e i (σ s) * β s j = if i = j then 1 else 0 := by
    intro i j
    have hi := hrep (Φ₀.e i) (Submodule.subset_span ⟨i, rfl⟩)
    refine sub_eq_zero.mp (Fintype.linearIndependent_iff.mp Φ₀.independent
      (fun j => ∑ s, Φ₀.e i (σ s) * β s j - if i = j then 1 else 0) ?_ j)
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, sub_eq_zero]
    conv_rhs => rw [hi]
    simp only [← hβ, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  obtain ⟨D', hD'⟩ : ∃ D' : Fin m → Derivation k K K, ∀ s, D' s = ∑ i, algebraMap k K (β s i) • Φ₀.D i :=
    ⟨_, fun _ => rfl⟩
  have com_102 : ∀ s a, ω.value_1 a o ξ (D' s) = algebraMap k K (e' s a) := by
    intro s a
    have h1 : e' s a = ∑ i, β s i * Φ₀.e i a := by
      rw [← hβ s]
      simp [Finset.sum_apply]
    rw [hD', function_field_specialization, h1]
    simp [Φ₀.value_eq_sum_over_extensions]
  have hli : LinearIndependent K D' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    have h := congrArg (fun D : Derivation k K K => ω.value_1 (σ t) o ξ D) hc
    simp only [function_field_specialization, com_102, h_loc_19121] at h
    simpa [HomogeneousCoefficientSystem.value_1] using h
  have commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span K (Set.range D') := by
    rw [← Φ₀.D.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h : Φ₀.D i = ∑ s, algebraMap k K (Φ₀.e i (σ s)) • D' s := by
      simp only [hD', Finset.smul_sum, smul_smul, ← map_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← map_sum, hγ]
      simp [apply_ite (algebraMap k K), ite_smul]
    rw [h]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  refine ⟨⟨Φ₀.reindex_auxiliary_polynomial, Φ₀.adjoin, m, Module.Basis.mk hli commuting_matrix_polynomial_relation, e', ?_, ?_, ?_⟩, σ, h_loc_19121⟩
  · refine Fintype.linearIndependent_iff.mpr fun c hc t => ?_
    have h := congrFun hc (σ t)
    simpa [Finset.sum_apply, h_loc_19121] using h
  · intro s a
    simpa using com_102 s a
  · intro b hb s l
    simp only [Module.Basis.mk_apply, hD', finite_derivation_apply, Derivation.smul_apply, smul_eq_mul]
    exact Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Φ₀.regular b hb i l)

end archimedean_bound_of_growth_duality
end Corollaries_1.LogCotangent_1
