module
public import P.SplitPolynomialVariables_M12160

public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Pol_100
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem finite_index_map_injective_1 {ι : Type} [DecidableEq ι] (T : Finset ι) :
    Function.Injective (split_variable_index T) := by
  intro a b hab
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · by_cases hb : b ∈ T <;> simp [split_variable_index, hb] at hab
  · by_cases ha : a ∈ T <;> simp [split_variable_index, ha] at hab
  · by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> simp [split_variable_index, ha, hb] at hab <;> simp [hab]

private theorem bounded_rename_of_le {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) : Bounded_1 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem coeff_coeff_sum_alg_equiv {S R : Type} (V : MvPolynomial (S ⊕ R) ℤ) (β : S →₀ ℕ)
    (γ : R →₀ ℕ) : ((sumAlgEquiv ℤ S R V).coeff β).coeff γ = V.coeff (Finsupp.sumElim β γ) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

private theorem degree_sum_elim {S R : Type} (β : S →₀ ℕ) (γ : R →₀ ℕ) :
    (Finsupp.sumElim β γ).degree = β.degree + γ.degree := by
  have hsplit : Finsupp.sumElim β γ = β.mapDomain Sum.inl + γ.mapDomain Sum.inr := by
    ext (x | x) <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  rw [hsplit, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

private theorem bounded_sum_equiv_coeff_2 {S R : Type} {g : ℕ} {V : MvPolynomial (S ⊕ R) ℤ}
    (hV : Bounded_1 g V) (β : S →₀ ℕ) : Bounded_1 g ((sumAlgEquiv ℤ S R V).coeff β) := by
  classical
  have hmem : ∀ γ ∈ ((sumAlgEquiv ℤ S R V).coeff β).support, Finsupp.sumElim β γ ∈ V.support := by
    intro γ hγ
    rw [mem_support_iff] at hγ ⊢
    rwa [coeff_coeff_sum_alg_equiv] at hγ
  have hinj : Function.Injective (Finsupp.sumElim β : (R →₀ ℕ) → (S ⊕ R →₀ ℕ)) := by
    intro γ γ' hγ
    ext x
    simpa using DFunLike.congr_fun hγ (Sum.inr x)
  refine ⟨Finset.sup_le fun γ hγ => ?_, ?_⟩
  · have hle : (Finsupp.sumElim β γ).degree ≤ V.totalDegree := le_totalDegree (hmem γ hγ)
    rw [degree_sum_elim] at hle
    change γ.degree ≤ g
    have := hV.1
    omega
  · calc ∑ γ ∈ ((sumAlgEquiv ℤ S R V).coeff β).support, (((sumAlgEquiv ℤ S R V).coeff β).coeff γ).natAbs
        = ∑ m ∈ ((sumAlgEquiv ℤ S R V).coeff β).support.map ⟨Finsupp.sumElim β, hinj⟩, (V.coeff m).natAbs := by
          simp [Finset.sum_map]
      _ ≤ ∑ m ∈ V.support, (V.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.1 hm
          exact hmem γ hγ
      _ ≤ 2 ^ g := hV.2

theorem multivariate_polynomial_estimate_23 : polynomial_coefficient_condition_3 := by
  intro ι _ T W g hW hg
  have eva_108 : split_polynomial_variables_1 T W ≠ 0 := by
    intro h
    apply hW
    apply rename_injective _ (finite_index_map_injective_1 T)
    apply (sumAlgEquiv ℤ _ _).injective
    simpa [split_polynomial_variables_1] using h
  obtain ⟨β, hβ, stable_subspace_of_commuting_span⟩ :=
    (split_polynomial_variables_1 T W).support.exists_min_image Finsupp.degree (support_nonempty.2 eva_108)
  exact ⟨β, mem_support_iff.1 hβ,
    bounded_sum_equiv_coeff_2 (bounded_rename_of_le (finite_index_map_injective_1 T) hg) β, stable_subspace_of_commuting_span⟩

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Pol_100
