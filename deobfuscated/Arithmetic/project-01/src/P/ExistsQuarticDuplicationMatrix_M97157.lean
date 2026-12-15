import P.WeightedIrreducibilityBounds_M55354
import P.ExistsUniformValuationBoundOfIsAlgebra_M84276
set_option autoImplicit false

namespace UniformPoints_1.ValuationSubringExtension
open IntermediateField Set UniformBounds_1
open ValuedFieldExtensions_6 (Over sup_coordinate_valuation)
open Fintype (card)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)

theorem universal_height_bound (uniform_points_of_local_bounds_2 : UniformPoints_1.valuation_extension_condition_9) (uniform_points_of_dehomogenization_1 : UniformPoints_1.intermediate_field_descent_condition_4) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (fix : UniformPoints_1.valuation_extension_hypothesis_5) (s e B C : ℕ)
    (tb : (fun s B : ℕ => universal_height_condition fun k K σ _ _ _ _ _ => IsAlgClosed k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → Bou_100 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ UniformBounds_1.map_aeval_eq_zero_of_ker_le k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, BoundedMatrixComparison k x σ O b → O.valuation φ * sup_coordinate_valuation O (U j) ^ J ≤ sup_coordinate_valuation O (U i) ^ J * ht x O ^ g) (B + s) C)
    (recursive_weight_bound : (fun s e : ℕ => field_tower_derivation_property s fun k _ σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, BoundedMatrixComparison k x σ O b → (valuation_subring_tuple_condition k O fun a => x (J a) / x b) → siegel_uniformization_1 O π → map_111 D (l * (2 * s + 1)) O π ∨
  ∃ g, PairedRepresentationBounds D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧ O.valuation (x b ^ (s + 4 * card σ * e) * (eval_complexity_bound D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g) s e)
    (emb : (fun s B : ℕ => field_tower_derivation_property s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, UniformBounds_1.map_aeval_eq_zero_of_ker_le k U = valuation_bounded_submodule D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ UniformBounds_1.map_aeval_eq_zero_of_ker_le k x ^ B) (s + 4 * s * e) B) :
    field_tower_derivation_property s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ C + 1 + 2 * e := by
  intro k K _ _ _ _ fg σ _ _ z D exists_valuation_comparison_family cl ne M hM x l u x1 top cont_diff_at_smul_fderiv_apply rel exists_witness_of_auxiliary_minor integral_field_realization_norm_of_coords
  have exists_congruent_lift_of_small_coordinates := recursive_weight_bound k K fg σ z D exists_valuation_comparison_family cl ne M hM x l u x1 top cont_diff_at_smul_fderiv_apply rel exists_witness_of_auxiliary_minor integral_field_realization_norm_of_coords
  have fx := fix s k K fg σ z D exists_valuation_comparison_family cl ne M hM x l u x1 top cont_diff_at_smul_fderiv_apply rel exists_witness_of_auxiliary_minor integral_field_realization_norm_of_coords
  beta_reduce at exists_congruent_lift_of_small_coordinates fx ⊢
  have exists_bezout_on_zero_locus := (le_of_le_off_zero exists_valuation_comparison_family.tb top).trans hM
  have r' : ∀ t, s ≤ t → Bou_100 k t x := fun t h n a y b c => (rel n a y b c).imp fun A q => ⟨q.1, q.2.1.trans h, q.2.2⟩
  have n' : ∀ t, s ≤ t → padic_matrix_condition D t x := fun t h m a => (integral_field_realization_norm_of_coords m a).imp fun g q => ⟨q.1, fun O o => (q.2 O o).mono (pow_le_pow_right' (one_le_height x O) h)⟩
  have em := emb k K fg σ z D exists_valuation_comparison_family cl ne M (hM.trans le_self_add) x l u x1 top cont_diff_at_smul_fderiv_apply (r' _ le_self_add)
    ⟨exists_witness_of_auxiliary_minor.1, exists_witness_of_auxiliary_minor.2.1, exists_witness_of_auxiliary_minor.2.2.1, fun b h => (exists_witness_of_auxiliary_minor.2.2.2 b h).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b le_self_add) _)⟩ (n' _ le_self_add)
  beta_reduce at em
  have t := tb k K fg σ cl M (hM.trans le_add_self) x x1 top (r' _ le_add_self)
  by_contra! lt
  choose ψ psi_cast_add U hU hψ using fun i : Fin (C + 1) => em (i + 1 + 2 * e) (by omega) (s + 4 * card σ * e) (by gcongr)
  obtain ⟨i, j, weighted_polynomial_degree, g, hg⟩ := t (fun i => Fin.append (fun a => ψ i * U i a) 0) fun i => ⟨fun q => by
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
  obtain ⟨φ, base_change_morphism, hφ⟩ := hg (l * (g + 1))
  obtain ⟨δ, hδ⟩ : ∃ δ, (j : ℕ) + 1 + 2 * e = i + 1 + 2 * e + (δ + 1) := ⟨j - i - 1, by omega⟩
  obtain ⟨a₀, e1⟩ := id x1
  have al : ∀ a, IsAlgebraic k (φ * (ψ j / ψ i) ^ (l * (g + 1)) * u ^ ((δ + 1) * (g + 1)) * x a) := fun a => fx (2 * s + 1) _ fun O b π pd un => by
    obtain ⟨J, lie_generators_eq_smul⟩ := (uniform_points_of_local_bounds_2 k K fg σ z D exists_valuation_comparison_family _ x top cl x1 cont_diff_at_smul_fderiv_apply).1 O b pd
    refine (exists_congruent_lift_of_small_coordinates (j + 1) j.1.succ_pos (by omega) O b J π pd lie_generators_eq_smul un).imp_right fun ⟨g', g1, g2⟩ => ?_
    have h := hφ O b pd
    obtain ⟨exi_122, bounded_rename_monomial_mul_var, t, o, d, -⟩ := pd
    have bounded_complexity_of_uniform_implication := (dvd_of_frequently_pow_dvd k K fg σ O t o d).1
    obtain ⟨wei_121, a', -⟩ := uniform_points_of_dehomogenization_1 k K fg σ z D exists_valuation_comparison_family O _ bounded_complexity_of_uniform_implication.2 lie_generators_eq_smul
    have hx : ∀ a, O.valuation (x a) ≤ O.valuation (x b) := fun a => (O.valuation_le_iff _ _).2 ⟨⟨_, bounded_rename_monomial_mul_var a⟩, div_mul_cancel₀ _ exi_122⟩
    have X : ht x O = O.valuation (x b) := le_antisymm (pointed_extension_bound (by simpa only [e1, map_one] using hx a₀) hx) (log_height_le_of_comparison x O b)
    have hu := (a' _ _ _).1 (exists_witness_of_auxiliary_minor.2.2.1 O bounded_complexity_of_uniform_implication)
    beta_reduce at hu
    rw [X] at h hu
    rw [hδ] at g2
    refine auxiliary_quartic_bounds (c := s + 4 * card σ * e) (m := i + 1 + 2 * e) exi_122 wei_121 (psi_cast_add i) (by rw [← e1]; exact bounded_rename_monomial_mul_var a₀) (bounded_rename_monomial_mul_var a) h (le_trans (by rw [map_mul, map_mul _ (ψ j)]; exact mul_le_mul' le_rfl g2)
      (frobenius_semilinear_generation (p := ψ j) (U := U j) bounded_complexity_of_uniform_implication.2 (fun a => ?_) ((hU j).ge (mem_valuation_submodule_iff.2 g1)))) (Finset.sup_le fun a _ => ?_) hu
    · exact (congrArg _ (Fin.append_left (fun a => ψ j * U j a) (0 : Fin s → K) a).symm).trans_le (valuation_le_sup_1 O _ _)
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · have := (a' _ _ _).1 (mem_valuation_submodule_iff.1 ((hU i).le (Submodule.subset_span (mem_range_self a))) O bounded_complexity_of_uniform_implication)
        beta_reduce at this ⊢
        rw [Fin.append_left, map_mul, map_mul, map_mul, map_pow, map_pow, ← X]
        exact mul_le_mul' le_rfl this
      · beta_reduce
        rw [Fin.append_right, Pi.zero_apply, map_zero]
        exact zero_le
  have h0 := mul_ne_zero (mul_ne_zero base_change_morphism (pow_ne_zero (l * (g + 1)) (div_ne_zero (psi_cast_add j) (psi_cast_add i)))) (pow_ne_zero ((δ + 1) * (g + 1)) exists_witness_of_auxiliary_minor.2.1)
  exact exists_valuation_comparison_family.tb.1.transcendental ne.some (hypersurface_bound_of_jacobian top x1 h0 al _)

theorem exists_quartic_duplication_matrix (uniform_points_of_local_bounds_2 : UniformPoints_1.valuation_extension_condition_9) (uniform_points_of_dehomogenization_1 : UniformPoints_1.intermediate_field_descent_condition_4) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (arithmetic_analytic_parametrization_base_change : SmoothHypersurfaces_1.EffectiveForm_1.primrec_computable_arithmetic_closure) : UniformPoints_1.arithmetic_polynomial_hypothesis_2 := by
  rintro ⟨eq_zero_of_forall_lie_eq_zero, matrix_tuple_value, tb⟩ ⟨cG, coordinate_field_condition_reindex, recursive_weight_bound⟩ ⟨block_matrix_complexity_bound, pE, emb⟩ fix
  have ad := fun f g a b => ((arithmetic_analytic_parametrization_base_change f g).2 a b).1
  have mu := fun f g a b => ((arithmetic_analytic_parametrization_base_change f g).2 a b).2.1
  have i0 : Computable fun s : ℕ => s := Computable.id
  exact ⟨_, ad _ _ (ad _ _ (matrix_tuple_value.comp (ad _ _ (pE.comp (ad _ _ i0 (mu _ _ (mu _ _ (.const 4) i0) coordinate_field_condition_reindex))) i0)) (.const 1)) (mu _ _ (.const 2) coordinate_field_condition_reindex), 
    fun s => universal_height_bound uniform_points_of_local_bounds_2 uniform_points_of_dehomogenization_1 dvd_of_frequently_pow_dvd fix s _ _ _ (tb _) (recursive_weight_bound s) (emb _)⟩

end UniformPoints_1.ValuationSubringExtension
