import P.NumberFieldCoordinateConditions_M69038
import P.ExistsIntegralAdjointSeparator_M57244

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.FiniteFieldExtension
open IntermediateField Set
theorem algebraic_adjoin_of_dimension_gap (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (pow : UniformBounds_1.differential_span_height_comparison) (vec : UniformBounds_1.scalar_matrix_of_derivation_relations) (associated_valuation : UniformBounds_1.prime_power_valuation_comparison) : UniformBounds_1.zilber_pink_height_bound_13 := by
  classical
  intro k Ω R _ _ _ _ _ _ _ _ fg ge r ψ homogeneous_descent_of_ratio_generation gt
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine ⟨r + 4, fun s hs L _ _ _ _ ι exists_uniform_valuation_bound_of_is_algebraic => ?_⟩
  obtain ⟨tendsto_inv_pow_at_top_zero, li, top⟩ := homogeneous_descent_of_ratio_generation
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R fg ge L (Fin s × Fin r) ι exists_uniform_valuation_bound_of_is_algebraic
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    nlinarith)
  obtain ⟨A, dA, -, hA⟩ := (associated_valuation k Ω R fg ge r ψ ⟨tendsto_inv_pow_at_top_zero, li, top⟩ (Fin s) L ι exists_uniform_valuation_bound_of_is_algebraic).2.2 (by rw [Fintype.card_fin]; omega) e
  choose c ν hν hc using hA
  obtain ⟨t, residue_approximation_of_discrete_norm, tb⟩ := transcendence_basis_tower _ top
  have exists_common_period_mod_ideal : t.Finite := (Set.finite_range fun p : Fin r × Fin r => ψ p.1 / ψ p.2).subset fun a h => let ⟨i, j, q⟩ := residue_approximation_of_discrete_norm h; ⟨(i, j), q.symm⟩
  have := exists_common_period_mod_ideal.fintype
  choose u u' hu using fun a : t => residue_approximation_of_discrete_norm a.2
  obtain ⟨D, hD, -⟩ := (exists_homogeneous_of_bounded_polynomial Ω R fg t _ tb).1
  have map_partial_sum : ((↑) : t → R) = fun a => ψ (u a) / ψ (u' a) := funext hu
  have n0 : ∀ i, ψ i ≠ 0 := li.ne_zero
  have key : ∀ δ : Derivation Ω L L, (∀ a ∈ Φ k ψ ι, δ a = 0) → ∀ a, δ a = 0 := fun δ h a => by
    have z := exists_quartic_duplication_matrix ψ ⟨0, tendsto_inv_pow_at_top_zero⟩ n0 ι ((Fin.castLEEmb (by omega)).prodMap (Function.Embedding.refl _)) ind u u' D (map_partial_sum ▸ tb) (fun a b => by rw [← hu]; exact hD.dual a b)
      (fun B μ δ' h' => vec Ω R r ψ B μ δ' gt ge li top h') δ (A.map δ * A⁻¹ :) (fun z => δ (c z) / c z)
      fun z => polynomial_expression_bound_map_of_monomials δ A dA (ι z ∘ ψ) (c z) (ν z) (fun a => h _ (hν z a)) (hc z) fun q => by
        have := congrFun (hc z) ⟨0, tendsto_inv_pow_at_top_zero⟩
        rw [q, zero_smul] at this
        exact (map_ne_zero (ι z)).2 (n0 _) this
    have le : ⨆ i, (ι i).fieldRange ≤ (analytic_comparison_of_trace (AlgHom.id Ω L) δ).exists_bounded_integer_kernel_generators := iSup_le fun i _ ⟨b, hb⟩ => hb ▸ z i b
    exact le (exists_uniform_valuation_bound_of_is_algebraic.1.ge trivial)
  generalize hE : adjoin Ω (Φ k ψ ι : Set L) = E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Ω E).injective
  obtain ⟨S, hS⟩ := fL
  have hS' : adjoin E (S : Set L) = ⊤ := top_unique fun a _ =>
    (adjoin_le_iff (T := (adjoin E (S : Set L)).restrictScalars Ω)).2 (subset_adjoin E (S : Set L)) (hS.ge trivial)
  obtain ⟨w, ws, exists_diagonalizing_matrix⟩ := transcendence_basis_tower _ hS'
  have := (S.finite_toSet.subset ws).fintype
  obtain ⟨D', hD', -⟩ := (exists_homogeneous_of_bounded_polynomial E L ⟨S, hS'⟩ w _ exists_diagonalizing_matrix).1
  refine exists_diagonalizing_matrix.isEmpty_iff_isAlgebraic.1 ⟨fun a => ?_⟩
  have z := key ((D' a).restrictScalars Ω) (fun b hb => (D' a).map_algebraMap ⟨b, hE.le (subset_adjoin Ω _ hb)⟩) a
  have o := hD'.dual a a
  rw [if_pos rfl] at o
  exact one_ne_zero (o.symm.trans z)
end UniformBounds_1.FiniteFieldExtension
