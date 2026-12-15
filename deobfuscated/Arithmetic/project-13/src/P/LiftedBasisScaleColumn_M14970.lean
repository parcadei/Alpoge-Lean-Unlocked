import P.SubmodulePreorder_M60356

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

def block_witt_lift_support_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) [W.IsDense] (D : CommonMeasureFamily W)
    (S : DerivationEmbeddingInvariance D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ), IsOpen U → U ⊆ ima_100 p → AffineRelationSystem p (recursive_weight_bound U) lam →
    S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) l) =
        S.co (recursive_weight_bound U) lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) ⊞₂ lam • PrimeLocalAnalysis.finite_coordinate_element W {signed_matrix_term p m ι l} ∧
      PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι l} (S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) l))

def prime_power_residue_action_compatibility : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (n : ℕ)
    (ζ : IndependentSum W n)
  (ξ : local_measure_index W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n)) (l : A)
  (N : Sig_100 W.M) (h : configuration_permutation_subgroup),
    siegel_uniformization_1 (fun ω α => Z α ω) → (∀ a, h • ζ Z a = ζ (fun α => prime_power_lift_condition_reindex h (Z α)) a) →
    (∀ {σ : Type} [Fintype σ] (w : Matrix σ A (witt_vector_ring p)) a, IntegralDifferentialBasis w →
      h • ξ Z w a = ξ (fun α => prime_power_lift_condition_reindex h (Z α)) w a) →
    level_set_compatibility ζ ξ Z l N → level_set_compatibility ζ ξ (fun α => prime_power_lift_condition_reindex h (Z α)) l (Sig_100.map (W.ratio_multiplier_eq h) N)

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

private theorem lifted_basis_scale_column {p : ℕ} [Fact p.Prime] [NeZero p] {A σ : Type}
    [DecidableEq A] (l : A)
    (t : (padic_matrix_set_transform p)ˣ) {w : Matrix σ A (witt_vector_ring p)} (hw : IntegralDifferentialBasis w) : IntegralDifferentialBasis (scale_witt_column l t w) := by
  let f : (A → padic_matrix_set_transform p) →ₗ[padic_matrix_set_transform p] (A → padic_matrix_set_transform p) :=
    { toFun := fun v k => if k = l then (t : padic_matrix_set_transform p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have prime_bound_of_valuation_reduction := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using prime_bound_of_valuation_reduction
    · simpa [f, hk] using prime_bound_of_valuation_reduction
  have exists_complementary_rank_minor : (fun α k => (scale_witt_column l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, scale_witt_column, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, scale_witt_column, hk]
  unfold IntegralDifferentialBasis
  rw [exists_complementary_rank_minor]
  exact hw.map' f ker

private theorem square_corner_bounds_unit_action {p : ℕ} [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (h : configuration_permutation_subgroup)
    (N : Sig_100 W.M) (D : ℕ)
    (t : (padic_matrix_set_transform p)ˣ) {x y : W.M.F} {c : ℝ} (hxy : SquareCornerBounds (unit_action_hom (N.tor p D t) • x) y c) :
    SquareCornerBounds (unit_action_hom ((Sig_100.map (W.ratio_multiplier_eq h) N).tor p D t) • (h • x)) (h • y) c := by
  have hk : Fin_101.is_measure_preserving (W.act.hom h) := W.ratio_multiplier_eq h
  change SquareCornerBounds (unit_action_hom ((Sig_100.map hk N).tor p D t) • induced_element_map hk x) (induced_element_map hk y) c
  rw [← Sig_100.map_104 N hk, ← induced_map_units_smul hk, square_corner_bounds_map_iff hk]
  exact hxy

theorem prime_matrix_residue_theorem : prime_power_residue_action_compatibility := by
  intro p _ _ W n ζ ξ A _ _ Z l N h _ hζ hξ ⟨the_104, tor⟩
  refine ⟨fun a => ?_, fun w a t hw => ?_⟩
  · have hk : Fin_101.is_measure_preserving (W.act.hom h) := W.ratio_multiplier_eq h
    show (Sig_100.map hk N).weighted_witt_matrix_condition (ζ (fun α => prime_power_lift_condition_reindex h (Z α)) a)
    rw [← hζ a]
    exact Fin_101.map_weighted_matrix_condition _ (hk Unit) N.adj_100 (the_104 a)
  · obtain ⟨c, hc⟩ := tor w a t hw
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have exists_full_root_presentation := square_corner_bounds_unit_action W h N D (transform_padic_unit D t) hD
    rw [hξ w a hw, hξ (scale_witt_column l t w) a (lifted_basis_scale_column l t hw)] at exists_full_root_presentation
    exact exists_full_root_presentation

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end
