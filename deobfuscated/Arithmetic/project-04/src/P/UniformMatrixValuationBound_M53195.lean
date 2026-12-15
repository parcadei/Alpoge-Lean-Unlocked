import P.ProjectiveSpecializationBound_M89480
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
import P.ExistsFiniteTranscendenceBasis_M54753
import P.ExistsIntermediateFieldWithIndepGenera_M86051
set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.LatticeBasis
open GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Set

theorem eval_complexity_reindex {k K σ τ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (ε : τ ≃ σ) (D : σ → Derivation k K K) (w : τ → K) :
    eval_complexity_bound D (w ∘ ε.symm) = eval_complexity_bound (D ∘ ε) w := by
  unfold eval_complexity_bound
  rw [← Matrix.det_submatrix_equiv_self ε]
  congr 1
  ext a b
  simp

theorem uniform_matrix_valuation_bound : UniformBounds_1.valuation_extension_statement := by
  intro exists_homogeneous_of_bounded_polynomial fn norm_sq_mul_pow_le_sum_of_squares k K _ _ _ _ ac fg
  obtain ⟨N, ξ, hξ⟩ := exists_finite_bihomogeneous_relations fg
  obtain ⟨n, y, hy⟩ := scale_upper_bound fg
  obtain ⟨D, hD, -⟩ := (exists_homogeneous_of_bounded_polynomial k K fg (Fin n) y hy).1
  choose m₀ hm using norm_sq_mul_pow_le_sum_of_squares
  obtain ⟨m, le⟩ : ∃ m, ∀ d ≤ n, m₀ d ≤ m := ⟨(Finset.range (n + 1)).sup m₀, fun d h => Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  obtain ⟨δ, δ0, c₀, r, μ, hμ⟩ := fn k K fg (Fin n) y D hD (Fin N) ξ
  refine ⟨Submodule.span k {(δ ^ (m + 2 * n * m + 1))⁻¹} * (Submodule.span k (insert 1 (range y)) ^ (c₀ * (m + 2 * n * m + 1)) * map_aeval_eq_zero_of_ker_le k μ),
    (Submodule.fg_span_singleton _).mul (((Submodule.fg_span ((finite_range y).insert 1)).pow _).mul (coordinate_chart_fg μ)), fun W gt => ?_⟩
  obtain ⟨h_loc_5420, d, z, D₀, -, -, hz, du, -⟩ := id gt
  obtain ⟨l, s, sub, hs⟩ := transcendence_basis_tower ξ hξ W
  have maps_to_sup := is_transcendence_basis_tower hz hs
  have e := scalar_tower_polynomial_comparison hy maps_to_sup
  obtain ⟨ε⟩ : Nonempty (Fin d ⊕ Fin l ≃ Fin n) := ⟨finSumFinEquiv.trans (finCongr e)⟩
  have pair_eq_code_of_equality : OrthogonalTripotentDecomposition z D₀ := ⟨h_loc_5420, hz, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have f1 : OrthogonalTripotentDecomposition (y ∘ ε) (D ∘ ε) := ⟨fg, hy.comp_equiv ε, fun a b => (hD.dual (ε a) (ε b)).trans (by simp)⟩
  obtain ⟨⟨D', f2, -⟩, char_zero_of_base_field⟩ := exists_homogeneous_of_bounded_polynomial k K fg _ _ maps_to_sup
  obtain ⟨J, complex_block_matrix, ch⟩ : ∃ J : K, J ≠ 0 ∧ ∀ u, eval_complexity_bound (D ∘ ε) u = J * eval_complexity_bound D' u := ⟨_, (char_zero_of_base_field _ _ f1).1, (char_zero_of_base_field _ _ f1).2 D' f2⟩
  refine ⟨_, Submodule.span_le.2 ?_, exists_intermediate_field_with_indep_generators W (Regular_1 D₀ m) (hm d m (le d (by omega)) k W z D₀ exists_iterate_stable_prime_subset gt hz du) (pow_ne_zero m complex_block_matrix)⟩
  rintro _ ⟨g, hg, rfl⟩
  have G : PairedRepresentationBounds D m (fun O => ht ξ O ^ (2 * n * m)) ((g : K) * J ^ m) := fun O o => by
    obtain ⟨a, ha, u, hu, eg⟩ : ∃ a : W, algebraMap W K a ∈ O ∧ ∃ u : Fin d → W, (∀ i, algebraMap W K (u i) ∈ O) ∧ g = a * eval_complexity_bound D₀ u ^ m := by
      rcases IntermediateFieldBases_1.comap_dvr_or_range_integral O o.1 (algebraMap W K) with h | h
      · exact ⟨g, h g, z, fun i => h _, by rw [eval_complexity_bound, du, Matrix.det_one, one_pow, mul_one]⟩
      · obtain ⟨a, u, e⟩ := hg _ h fun c => o.2 c
        exact ⟨a, a.2, fun i => u i, fun i => (u i).2, e⟩
    have hb : ∀ j, O.valuation (s j) ≤ ht ξ O := fun j => (log_height_le_of_comparison s O j).trans (log_height_monomials_le_1 sub)
    choose v wed_100 c hc hd using fun j => LatticeBasis.exi_104 (k := k) O (s j) (one_le_height ξ O) (hb j)
    have b : eval_complexity_bound D' (Sum.elim (algebraMap W K ∘ u) v) = algebraMap W K (eval_complexity_bound D₀ u) * ∏ j, c j :=
      eval_sum_elim_eq_algebra_map_mul (algebraMap W K) _ _ c (fun i j => (pair_eq_code_of_equality.exists_valuation_adapted_coordinates f2 (u j)).1 i) (fun i j => (pair_eq_code_of_equality.exists_valuation_adapted_coordinates f2 (u j)).2 i) fun i j =>
        (hd j (D' (.inr i))).trans (congrArg (c j * ·) ((f2.dual (.inr i) (.inr j)).trans (by simp)))
    have m1 : ∀ o, Sum.elim (algebraMap W K ∘ u) v o ∈ O := Sum.forall.2 ⟨hu, wed_100⟩
    have e1 : (g : K) = algebraMap W K a * algebraMap W K (eval_complexity_bound D₀ u) ^ m := by
      rw [← map_pow, ← map_mul, ← eg]
      rfl
    refine ⟨Sum.elim (algebraMap W K ∘ u) v ∘ ε.symm, fun i => m1 _, ?_⟩
    rw [eval_complexity_reindex, ch, b, e1]
    exact pairing_bound_of_geometric_decay O c (one_le_height ξ O) hc (by omega) ha _ J
  have := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (R := k) (δ ^ (m + 2 * n * m + 1))⁻¹) (hμ m _ _ G)
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ δ0)] at this
end UniformBounds_1.LatticeBasis
