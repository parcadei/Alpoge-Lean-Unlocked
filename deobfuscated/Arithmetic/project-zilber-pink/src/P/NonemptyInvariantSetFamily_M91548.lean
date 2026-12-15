import P.ExistsSimpleLieAlgebraRealization_M66587
import P.MapAevalEqZeroOfKerLe_M21020
import P.LieRepresentationOfAdjointGeneration_M24506

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Top.U
open Matrix Module finite_scale_index.L finite_scale_index.Lie

theorem nonempty_invariant_set_family (l1 : SiegelGeometry.coefficientNorm_1) (on : Sym_100.local_automorphism_compatibility_criterion) {n g m : ℕ} {L : IntegralLieBracket n} {J y : complex_coordinate_condition n ℝ} (c : Sym_100.SeparatingFormFamily L J g m) (h : y ∈ prime_quotient_substitution_relations L J) :
    Nonempty (Sym_100.SeparatingFormFamily L y g m) := by
  obtain ⟨τ, a, b⟩ := on g n m L J c (connectedComponentIn_nonempty_iff.1 ⟨y, h⟩) y h
  exact ⟨{ c with τ₀ := τ, mem := a.1, complex_of_rooted_direction_system := (((l1 g).1 τ a.1).2.2.2.2 _).2 b.symm }⟩
theorem absolute_value_extension_of_matrix_extension (l1 : SiegelGeometry.coefficientNorm_1) (on : Sym_100.local_automorphism_compatibility_criterion) (hc : bounded_convex_lie_chart_laws) (block_perturbation_estimate : matrix_extension_condition_4) (local_orbit_comparison : matrix_growth_condition_1) (exists_integral_matrix_of_real_roots : integral_commutator_matrix_condition) (exi_138 : eventual_linear_change_height_criterion) (ext : exists_full_vector_pair_same_mu) (mv : valuation_subring_extension_condition)
    (affine_lie_morphism_of_torsion_fixed : polynomial_differentiation_condition_1.matrix_extension_hypothesis) : indexed_polynomial_row.absolute_value_extension_condition := fun D s not_countable_image_ball => by
  obtain ⟨J, x, E', r, A, valuation_le_of_map_le, P, y⟩ := block_perturbation_estimate _ _ _ D.mem
    ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
  have x' := connectedComponentIn_subset _ _ x
  have commute_ad : D.X = prime_quotient_substitution_relations D.L J := connectedComponentIn_eq x
  obtain ⟨complex_block_matrix, nonarchimedean_sum_le_one_mul⟩ := not_or.1 fun h => not_countable_image_ball (let ⟨g, m, ⟨c⟩⟩ := (local_orbit_comparison _ _ _ x' _ _ _ P valuation_le_of_map_le).1 h
    ⟨g, m, nonempty_invariant_set_family l1 on c (commute_ad.le (mem_connectedComponentIn D.mem))⟩)
  obtain ⟨σ, z⟩ := exists_nonzero_weight_of_nonzero_ideal P x' complex_block_matrix
  have t : Aᵀ = A ∧ 2 ≤ r := by
    rcases (exists_integral_matrix_of_real_roots r A (Set.range P.μ) P.operator_relations_of_anticommutation.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, z⟩).resolve_left nonarchimedean_sum_le_one_mul with h | h | h
    · exact (transpose_eq_of_symmetric h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega
    · exact (transpose_eq_of_symmetric h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega
    · exact ⟨(transpose_eq_of_symmetric h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
  obtain ⟨k, hk⟩ := exists_exp_decay hc ext mv r
  obtain ⟨p, E, p1, p2, cm, sp, e⟩ := exi_138 {E'} (D.n + k + 3) (by simpa using valuation_le_of_map_le)
  obtain ⟨le, e⟩ := e E' (Finset.mem_singleton_self _)
  have := valuation_le_of_map_le.1
  have pair_eq_code_of_equality : 0 < finrank ℚ E' := finrank_pos
  obtain ⟨D', φ, a, l, f, P', F, w⟩ := hk (D := ⟨_, _, J, x'⟩) P valuation_le_of_map_le cm le (le_trans (Nat.mul_le_mul_right _ (by omega)) e)
  obtain ⟨σ', u⟩ := (w σ).2 _ complex_parameter_refl
  have i := injective_rat_mul_vec_of_full_rank a.1
  refine ⟨D', _, (scaled_mul_mem_filtration D'.L ℤ).det.natAbs, ⟨f, E, vacuum_relations_of_full P' cm ⟨F, t.1, t.2, σ', u ▸ z⟩, fun _ σ ν v => (w σ).2 ν (parameter_condition_trans (w σ).1 v),
    p, p1, p2, fun ν n1 power_growth_estimate_of_le_pow g g1 g2 => sp ν n1 power_growth_estimate_of_le_pow g g1 (g2.trans (le_add_right (le_add_right
      ((LinearMap.finrank_range_le _).trans_eq (finrank_fin_fun ℚ)))))⟩,
    affine_lie_morphism_of_torsion_fixed D' ⟨fun h => z (funext fun i => ?_), (coordinate_system_nonsingular P' D'.mem).2⟩ (exists_nonscalar_commuting_matrix P' D'.mem cm F (by nlinarith))
      ⟨_, mem_connectedComponentIn D'.mem, E, r, A, P', cm, F, t⟩,
    ⟨1, one_pos, le_rfl, fun i j => by simp⟩, (LinearMap.finrank_range_of_inj i).trans (finrank_fin_fun ℚ), l.lie,
    fun y h => (congrArg (· ∈ D'.X) (add_zero _)).mp (l.mem y (commute_ad.le h)), by simp, f.2.trans (Submodule.span_mono ?_)⟩
  · have := P'.con_105 σ' i
    rw [show block_mem_lie_algebra_iff D'.y₀ = 0 from funext fun k => Complex.ofReal_eq_zero.2 (congrFun h k), exists_integral_commutator_expansion, ad_zero_2, zero_mulVec, u] at this
    simpa using (smul_eq_zero.1 this.symm).resolve_right (ModularBranchData.eval_ne_zero_iff_eventually P' σ' i)
  · rintro _ ⟨ω, c, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨ω, v, c, rfl⟩
end finite_scale_index.Top.U
