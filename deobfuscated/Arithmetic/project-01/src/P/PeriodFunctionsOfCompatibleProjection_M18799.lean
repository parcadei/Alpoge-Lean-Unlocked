import P.MonicSpecializationBound_M82119
import P.BaseEstimateOfNormTransform_M12919

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.explicit_inequalities_dedekind_condition

open ComplexArithmetic.K is_dependent_over_set Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {e : V (Fin g) →ₗ[ℝ] V (Fin g)}

theorem sym_projection_decomposition (he : CompatibleSelfAdjointProjection Ω e) (a b : V (Fin g)) :
    sym (a - e a) (b - e b) + sym (e a) (e b) = sym a b := by
  have h₁ : sym (e a) (e b) = sym a (e b) := by rw [he.adjoint, he.idempotent]
  have h₂ : sym (e a) b = sym a (e b) := he.adjoint a b
  simp only [sym, Prod.fst_sub, Prod.snd_sub, sub_dotProduct, dotProduct_sub] at h₁ h₂ ⊢
  linarith

theorem period_functions_of_compatible_projection (h_mem_2487 : Adj_101 Ω) (he : CompatibleSelfAdjointProjection Ω e) {L : AddSubgroup (auxiliary_index_type (Fin g))}
    {F₁ F₂ : V (Fin g) → ℂ} (c : ℕ) (h₁ : period_function_condition_1 Ω (NondegenerateAdjointRepresentation (Fin g)) (2 ^ 2) F₁)
    (h₂ : period_function_condition_1 Ω (NondegenerateAdjointRepresentation (Fin g)) (2 ^ 2) F₂)
    (int : ∀ l ∈ L, (∃ m, (c : ℝ) • (chain_of_injective_reindexing l - e (chain_of_injective_reindexing l)) = exists_kernel_vector_or_bounded_multiplier m) ∧ ∃ m, (c : ℝ) • e (chain_of_injective_reindexing l) = exists_kernel_vector_or_bounded_multiplier m) :
    period_function_condition_1 Ω L ((2 * c) ^ 2) fun x => F₁ ((c : ℝ) • (x - e x)) * F₂ ((c : ℝ) • e x) := by
  obtain ⟨N, hN⟩ := he.linear
  obtain ⟨N', hN'⟩ := he.one_sub_block_diagonal.linear
  have scale (a b : V (Fin g)) : ((2 ^ 2 : ℕ) : ℝ) * sym ((c : ℝ) • (a - e a)) ((c : ℝ) • (b - e b)) +
      ((2 ^ 2 : ℕ) : ℝ) * sym ((c : ℝ) • e a) ((c : ℝ) • e b) = (((2 * c) ^ 2 : ℕ) : ℝ) * sym a b := by
    rw [AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_right_2, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_right_2, ← sym_projection_decomposition he a b]
    push_cast
    ring
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · have := DifferentiablePointGerm.witt_filtration_finset_prod h_mem_2487 (α := Fin 2) (W := fun _ => Ω) (fun _ => h_mem_2487) (l := fun _ => (c : ℝ) ^ 2 * ((2 ^ 2 : ℕ) : ℝ))
      (G := ![fun y => F₁ ((c : ℝ) • y), fun y => F₂ ((c : ℝ) • y)])
      (Fin.forall_fin_two.2 ⟨differentiable_germ_smul h₁.1 _, differentiable_germ_smul h₂.1 _⟩) ![LinearMap.id - e, e] ![N', N]
      (Fin.forall_fin_two.2 ⟨hN', hN⟩) (k := (((2 * c) ^ 2 : ℕ) : ℝ)) (fun a b => by
        rw [Fin.sum_univ_two, ← scale]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.sub_apply, LinearMap.id_apply,
          AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_right_2]
        ring)
    convert this using 1
    funext x
    simp [Fin.prod_univ_two]
  · obtain ⟨⟨m₁, hm₁⟩, m₂, hm₂⟩ := int l hl
    have e₁ := congrFun (h₁.2 _ (lattice_pair_index_mem m₁)) ((c : ℝ) • (x - e x))
    have e₂ := congrFun (h₂.2 _ (lattice_pair_index_mem m₂)) ((c : ℝ) • e x)
    simp only [trdeg_of_independent_coordinate_polynomials, reindex_lattice_embedding] at e₁ e₂ ⊢
    have s₁ : (c : ℝ) • (x + chain_of_injective_reindexing l - e (x + chain_of_injective_reindexing l)) = (c : ℝ) • (x - e x) + exists_kernel_vector_or_bounded_multiplier m₁ := by
      rw [← hm₁, map_add, ← smul_add]
      congr 1
      abel
    have s₂ : (c : ℝ) • e (x + chain_of_injective_reindexing l) = (c : ℝ) • e x + exists_kernel_vector_or_bounded_multiplier m₂ := by rw [← hm₂, map_add, smul_add]
    have hex : ex (((((2 * c) ^ 2 : ℕ) : ℝ) : ℂ) * (sym (chain_of_injective_reindexing l) x : ℂ)) =
        ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (sym (exists_kernel_vector_or_bounded_multiplier m₁) ((c : ℝ) • (x - e x)) : ℂ)) *
          ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (sym (exists_kernel_vector_or_bounded_multiplier m₂) ((c : ℝ) • e x) : ℂ)) := by
      rw [← AdjointGeneratingTriple.determinant_product_equations_add, ← hm₁, ← hm₂]
      congr 1
      exact_mod_cast (scale (chain_of_injective_reindexing l) x).symm
    rw [s₁, s₂, ← e₁, ← e₂, hex]
    ring

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.explicit_inequalities_dedekind_condition
