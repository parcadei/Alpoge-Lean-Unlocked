import P.IterateGrowthBounds_M33989
import P.ExistsUniformValuationBoundOfIsAlgebra_M84276
import P.ExistsRescaledParameterBounds_M15349
set_option autoImplicit false

namespace UniformPoints_1.ValuedSubmodules.W
open IntermediateField Set UniformBounds_1 ValuationSubringExtension
open UniformPoints_1.W (differential_height_operator_expansion has_normalized_inverse_data)
open ValuedFieldExtensions_6 (Over sup_coordinate_valuation)
open Fintype (card)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)

theorem universal_height_bound (mem_of_iterate_smul_relation : UniformPoints_1.W.theta_locus_cardinality_criterion) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (fix : UniformPoints_1.W.valuation_extension_hypothesis_5) (s e B C : ℕ)
    (tb : (fun s B : ℕ => universal_height_condition fun k K σ _ _ _ _ _ => IsAlgClosed k → Uncountable k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → Bou_100 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ UniformBounds_1.map_aeval_eq_zero_of_ker_le k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, BoundedMatrixComparison k x σ O b → O.valuation φ * sup_coordinate_valuation O (U j) ^ J ≤ sup_coordinate_valuation O (U i) ^ J * ht x O ^ g) (B + s) C)
    (recursive_weight_bound : (fun s e : ℕ => UniformPoints_1.W.field_tower_derivation_property s fun k K σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, differential_height_operator_expansion k x O b J → siegel_uniformization_1 O π → map_111 D (l * (2 * s + 1)) O π ∨
  ∃ r ≤ e * (2 * s + 1), ((valuation_subring_tuple_condition k O fun a => x (J a) / x b) → r = 0) ∧ ∃ g, PairedRepresentationBounds D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ r * x b ^ (s + 4 * card σ * e) * eval_complexity_bound D u ^ (m + 2 * e)) ≤ O.valuation g) s e)
    (emb : (fun s B : ℕ => UniformPoints_1.W.field_tower_derivation_property s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, UniformBounds_1.map_aeval_eq_zero_of_ker_le k U = valuation_bounded_submodule D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ UniformBounds_1.map_aeval_eq_zero_of_ker_le k x ^ B) (s + 4 * s * e) B)
    {N : ℕ} (hN : N = s ^ s * (s * (s * (e * (2 * s + 1))))) : UniformPoints_1.W.field_tower_derivation_property s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ 2 ^ N * C + 1 + 2 * e := by
  intro k K _ _ _ _ fg σ _ _ z D exists_valuation_comparison_family cl unit_of_sub_mem_nonunits ne M hM x l u x1 top cont_diff_at_smul_fderiv_apply rel exists_witness_of_auxiliary_minor integral_field_realization_norm_of_coords
  have exists_congruent_lift_of_small_coordinates := recursive_weight_bound k K fg σ z D exists_valuation_comparison_family cl unit_of_sub_mem_nonunits ne M hM x l u x1 top cont_diff_at_smul_fderiv_apply rel exists_witness_of_auxiliary_minor integral_field_realization_norm_of_coords
  have fx := fix s k K fg σ z D exists_valuation_comparison_family cl unit_of_sub_mem_nonunits ne M hM x l u x1 top cont_diff_at_smul_fderiv_apply rel exists_witness_of_auxiliary_minor integral_field_realization_norm_of_coords
  beta_reduce at exists_congruent_lift_of_small_coordinates fx ⊢
  have exists_bezout_on_zero_locus := (le_of_le_off_zero exists_valuation_comparison_family.tb top).trans hM
  have r' : ∀ t, s ≤ t → Bou_100 k t x := fun t h n a y b c => (rel n a y b c).imp fun A q => ⟨q.1, q.2.1.trans h, q.2.2⟩
  have n' : ∀ t, s ≤ t → padic_matrix_condition D t x := fun t h m a => (integral_field_realization_norm_of_coords m a).imp fun g q => ⟨q.1, fun O o => (q.2 O o).mono (pow_le_pow_right' (one_le_height x O) h)⟩
  have em := emb k K fg σ z D exists_valuation_comparison_family cl unit_of_sub_mem_nonunits ne M (hM.trans le_self_add) x l u x1 top cont_diff_at_smul_fderiv_apply (r' _ le_self_add)
    ⟨exists_witness_of_auxiliary_minor.1, exists_witness_of_auxiliary_minor.2.1, exists_witness_of_auxiliary_minor.2.2.1, fun b h => (exists_witness_of_auxiliary_minor.2.2.2 b h).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b le_self_add) _)⟩ (n' _ le_self_add)
  beta_reduce at em
  have t := tb k K fg σ cl unit_of_sub_mem_nonunits M (hM.trans le_add_self) x x1 top (r' _ le_add_self)
  by_contra! lt
  obtain ⟨a₀, e1⟩ := id x1
  choose ψ psi_cast_add U hU hψ using fun i : Fin (2 ^ N * C + 1) => em (i + 1 + 2 * e) (by omega) (s + 4 * card σ * e) (by gcongr)
  have : Nonempty (ValuationSubring K) := ⟨⊤⟩
  choose E hE using fun (J : σ → Fin M) i => zpow_mul_mem_padic_int_iff (mem_of_iterate_smul_relation k K fg σ z D exists_valuation_comparison_family _ x top s (x ∘ J) i x1 rel (range_comp_subset_range J x)).1
  obtain ⟨f, hf⟩ := exists_fiber_sum_ge_div (N := N) C (κ := (σ → Fin M) × σ × Fin s × Fin (e * (2 * s + 1))) (by
    have := a₀.pos
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hN]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left hM _).trans (Nat.pow_le_pow_right (by omega) exists_bezout_on_zero_locus)) (Nat.mul_le_mul_right _ exists_bezout_on_zero_locus))
    fun i q => Moc_103 D x (s + 4 * card σ * e) (i + 1 + 2 * e) (ψ i) (Fin.append (fun a => ψ i * U i a) (0 : Fin s → K)) (E q.1 q.2.1 q.2.2.1) q.2.2.2
  have hV : ∀ i, Fin.append (fun a => ψ i * U i a) (0 : Fin s → K) ≠ 0 ∧ ∀ a, Fin.append (fun a => ψ i * U i a) (0 : Fin s → K) a ∈ UniformBounds_1.map_aeval_eq_zero_of_ker_le k x ^ (B + s) := fun i => ⟨fun q => by
    obtain ⟨g, symmetric_shear_conjugation, hg⟩ := n' (s + 4 * card σ * e) le_self_add (i + 1 + 2 * e) (by omega)
    refine symmetric_shear_conjugation ((Submodule.span_le (p := ⊥)).2 (range_subset_iff.2 fun a => ?_) ((hU i).ge (mem_valuation_submodule_iff.2 hg)))
    exact (mul_eq_zero.1 ((Fin.append_left (fun a => ψ i * U i a) (0 : Fin s → K) a).symm.trans (congrFun q _))).resolve_left (psi_cast_add i), fun a => by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · beta_reduce
      rw [Fin.append_left]
      exact exists_uniform_valuation_bound_of_is_algebraic x1 B s (hψ i a)
    · beta_reduce
      rw [Fin.append_right]
      exact zero_mem _⟩
  obtain ⟨i, j, weighted_polynomial_degree, g, hg⟩ := t (fun i => Fin.append (fun a => ψ (f i) * U (f i) a) 0) fun i => hV (f i)
  replace hf := hf i j
  replace weighted_polynomial_degree := f.strictMono weighted_polynomial_degree
  beta_reduce at hf hg
  generalize f i = i, f j = j at hf weighted_polynomial_degree hg
  obtain ⟨φ, base_change_morphism, hφ⟩ := hg (l * (g + 1))
  obtain ⟨δ, hδ⟩ : ∃ δ, (j : ℕ) + 1 + 2 * e = i + 1 + 2 * e + (δ + 1) := ⟨j - i - 1, by omega⟩
  have al : ∀ a, IsAlgebraic k (φ * (ψ j / ψ i) ^ (l * (g + 1)) * u ^ ((δ + 1) * (g + 1)) * x a) := fun a => fx (2 * s + 1) _ fun O b J π go un => by
    refine (exists_congruent_lift_of_small_coordinates (j + 1) j.1.succ_pos (by omega) O b J π go un).imp_right fun ⟨r, rR, tendsto_inv_pow_at_top_zero, g', g1, g2⟩ => ?_
    obtain ⟨pd, go⟩ := go
    have h := hφ O b pd
    obtain ⟨exi_122, bounded_rename_monomial_mul_var, t, o, d, -⟩ := pd
    obtain ⟨bounded_complexity_of_uniform_implication, -, -, up, -⟩ := dvd_of_frequently_pow_dvd k K fg σ O t o d
    have a' := fun m g γ => (finite_bound_of_analytic_condition k K fg σ z D exists_valuation_comparison_family O bounded_complexity_of_uniform_implication).2.1 _ o m g γ (up π un) (by rwa [Function.update_self])
    have distinguished_relation_term_1 := (dvd_of_frequently_pow_dvd k K fg σ O _ o (up π un)).2.1
    generalize Function.update t o π = v at a' distinguished_relation_term_1
    have hx : ∀ a, O.valuation (x a) ≤ O.valuation (x b) := fun a => (O.valuation_le_iff _ _).2 ⟨⟨_, bounded_rename_monomial_mul_var a⟩, div_mul_cancel₀ _ exi_122⟩
    have X : ht x O = O.valuation (x b) := le_antisymm (pointed_extension_bound (by simpa only [e1, map_one] using hx a₀) hx) (log_height_le_of_comparison x O b)
    have hu := (a' _ _ _).1 (exists_witness_of_auxiliary_minor.2.2.1 O bounded_complexity_of_uniform_implication)
    beta_reduce at hu
    have wei_121 : eval_complexity_bound D v ≠ 0 := fun q => by
      rw [q, map_zero, zero_pow exists_witness_of_auxiliary_minor.1.ne', mul_zero] at hu
      exact exists_witness_of_auxiliary_minor.2.1 ((Valuation.zero_iff _).1 (le_zero_iff.1 hu))
    obtain ⟨ρ, lo, hi⟩ := exists_rescaled_parameter_bounds (c := s + 4 * card σ * e) (m := i + 1 + 2 * e) (m' := j + 1 + 2 * e) (p := ψ i) (p' := ψ j) (U := Fin.append (fun a => ψ i * U i a) (0 : Fin s → K))
      (U' := Fin.append (fun a => ψ j * U j a) (0 : Fin s → K)) un distinguished_relation_term_1
      (fun w q => by simpa only [one_mul, pow_one] using (a' 1 (eval_complexity_bound D w) 1).1 ⟨w, q, by rw [one_mul, pow_one]⟩) X (Finset.sup_le fun a _ => by
        refine Fin.addCases (fun a => ?_) (fun a => ?_) a
        · have := (a' _ _ _).1 (mem_valuation_submodule_iff.1 ((hU i).le (Submodule.subset_span (mem_range_self a))) O bounded_complexity_of_uniform_implication)
          beta_reduce at this ⊢
          rw [Fin.append_left, map_mul, map_mul, map_mul, map_pow, map_pow, ← X]
          exact mul_le_mul' le_rfl this
        · beta_reduce
          rw [Fin.append_right, Pi.zero_apply, map_zero]
          exact zero_le) r
      ⟨π, un, fun w q => le_trans (by
        have := mul_le_mul' (le_refl (O.valuation (ψ j))) (g2 w q)
        simpa only [X, map_mul, map_pow, mul_assoc] using this) (frobenius_semilinear_generation (p := ψ j) (U := U j) bounded_complexity_of_uniform_implication.2
          (fun a => (congrArg _ (Fin.append_left (fun a => ψ j * U j a) (0 : Fin s → K) a).symm).trans_le (valuation_le_sup_1 O _ _)) ((hU j).ge (mem_valuation_submodule_iff.2 g1)))⟩ fun ρ p => by
      rcases go with lie_generators_eq_smul | ⟨sub, o', exists_continuous_polynomial_divided_difference⟩
      · exact absurd (p.trans_eq (tendsto_inv_pow_at_top_zero lie_generators_eq_smul)) ρ.not_lt_zero
      · choose J' blo_104 using fun a => sub (mem_range_self a)
        obtain ⟨n, q⟩ := hE J' o' (show is_valuation_minimal k O (x ∘ J') o' from (funext blo_104 : x ∘ J' = _) ▸ exists_continuous_polynomial_divided_difference)
        have := congrFun hf (J', o', n, ⟨ρ, p.trans_le rR⟩)
        dsimp only at this
        rw [q] at this
        exact this.mp
    rw [X] at h hu
    rw [hδ] at lo
    rw [← mul_div_mul_right (ψ j) (ψ i) (pow_ne_zero ρ un.1)]
    exact auxiliary_quartic_bounds exi_122 wei_121 (mul_ne_zero (psi_cast_add i) (pow_ne_zero ρ un.1)) (by rw [← e1]; exact bounded_rename_monomial_mul_var a₀) (bounded_rename_monomial_mul_var a) h lo hi hu
  have h0 := mul_ne_zero (mul_ne_zero base_change_morphism (pow_ne_zero (l * (g + 1)) (div_ne_zero (psi_cast_add j) (psi_cast_add i)))) (pow_ne_zero ((δ + 1) * (g + 1)) exists_witness_of_auxiliary_minor.2.1)
  exact exists_valuation_comparison_family.tb.1.transcendental ne.some (hypersurface_bound_of_jacobian top x1 h0 al _)

theorem exists_quartic_duplication_matrix (tb : UniformPoints_1.W.integer_matrix_family_condition) (recursive_weight_bound : UniformPoints_1.W.valuation_bound_for_powered_evaluation) (emb : UniformPoints_1.W.valuation_extension_assumption) (fix : UniformPoints_1.W.valuation_extension_hypothesis_5) (mem_of_iterate_smul_relation : UniformPoints_1.W.theta_locus_cardinality_criterion) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) : UniformPoints_1.W.bounded_hypersurface_condition_2 := by
  obtain ⟨eq_zero_of_forall_lie_eq_zero, matrix_tuple_value, tb⟩ := tb
  obtain ⟨cG, coordinate_field_condition_reindex, recursive_weight_bound⟩ := recursive_weight_bound
  obtain ⟨block_matrix_complexity_bound, pE, emb⟩ := emb
  refine ⟨_, fun s => ?_, fun s => universal_height_bound mem_of_iterate_smul_relation finite_bound_of_analytic_condition dvd_of_frequently_pow_dvd fix s _ _ _ (tb _) (recursive_weight_bound s) (emb _) rfl⟩
  have e : has_normalized_inverse_data 7 10000 s (cG s) := has_normalized_inverse_data.mono (coordinate_field_condition_reindex s)
  have a : has_normalized_inverse_data 7 10010 s (s + 4 * s * cG s) := .add .measure_singleton_eq_zero (.mul (.mul .exists_exponential_counting_parameters .measure_singleton_eq_zero) e.mono)
  have b : has_normalized_inverse_data 7 20020 s (block_matrix_complexity_bound (s + 4 * s * cG s) + s) := .add (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (pE _) a).mono .measure_singleton_eq_zero
  have c : has_normalized_inverse_data 7 100020020 s (eq_zero_of_forall_lie_eq_zero (block_matrix_complexity_bound (s + 4 * s * cG s) + s)) := (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (matrix_tuple_value _) b).mono
  have n : has_normalized_inverse_data 7 10010 s (2 ^ (s ^ s * (s * (s * (cG s * (2 * s + 1)))))) :=
    .pow .exists_exponential_counting_parameters (.mul (.pow .measure_singleton_eq_zero .measure_singleton_eq_zero) (.mul .measure_singleton_eq_zero (.mul .measure_singleton_eq_zero (.mul e.mono (.resolution_step_of_smooth (.mul .exists_exponential_counting_parameters .measure_singleton_eq_zero))))))
  exact has_normalized_inverse_data.mono (j := 100020030) (.add (.resolution_step_of_smooth (.mul n.mono c.mono)) (.mul .exists_exponential_counting_parameters e.mono))

end UniformPoints_1.ValuedSubmodules.W
