module

public import P.ExistsRescaledParameterBounds_M04764
import P.EventuallyNormSubFderivLeSecondVariabl_M36795

@[expose] public section

open scoped NNReal
noncomputable section
namespace Ari_102.Pri_101.PrimeWeights
open MetricCone PrimeLocalAnalysis FiniteWeights_9
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

def mul_eq_map_inv_of_inv_eq (Γ : Type) [AddCommGroup Γ] : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.2, c.1 + c.2)
  invFun c := (c.2 - c.1, c.1)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)

omit [AddCommGroup Γ] in
theorem equivariant_filtration_smul_1 {x : (characteristic_locus → Γ) → W.M.F} (hx : EquivariantFiltrationAssignment x) (c : ℝ≥0) : EquivariantFiltrationAssignment fun E => c • x E :=
  ⟨hx.eqv.smul c, fun E hE => (hx.preserved_under_nonneg_shift E hE).smul c⟩

variable [W.IsDense] {x y : (characteristic_locus → Γ) → W.M.F}
theorem equivariant_order_comparison (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (c : ℝ≥0) (hx' : EquivariantFiltrationAssignment (bounded_multiplier_of_cell_bounds W c x)) (hy' : EquivariantFiltrationAssignment (bounded_multiplier_of_cell_bounds W c y))
    {E E' V V' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 (exi_114 E E') (exi_114 V V'))) :
    filtration_level_condition_bounded_filtration_map (exi_114 E V) ((x E' ⊞₂ c • witt_lift_matrix_condition W fun ω => E ω + E' ω) ⊞₂ (y V' ⊞₂ c • witt_lift_matrix_condition W fun ω => V ω + V' ω)) =
      bounded_multiplier_of_cell_bounds W c x E ⊞₂ bounded_multiplier_of_cell_bounds W c y V := by
  obtain ⟨u, u', ind⟩ := uniform_pair_iff.1 h
  have hF : EquivariantFiltrationAssignment fun E : characteristic_locus → Γ => c • witt_lift_matrix_condition W E := equivariant_filtration_smul_1 equivariant_valuation_assignment c
  have fix : ∀ {z : (characteristic_locus → Γ) → W.M.F} {A A' : characteristic_locus → Γ}, Eqv z → siegel_uniformization_1 (exi_114 A A') →
      bou_100 (exi_114 A A') (z A' ⊞₂ c • witt_lift_matrix_condition W fun ω => A ω + A' ω) := fun hz hA =>
    ((rescaled_bounds_eqv hz hF.eqv).comp (uniform_fibers_of_equiv (mul_eq_map_inv_of_inv_eq Γ).toEquiv)).exists_base_coordinates_of_galois_stable_line hA
  have mab_100 := polar_comparison_of_indep ind (observable_relation_prime_power_zero_one E E') (observable_relation_prime_power_zero_one V V') (fix hx.eqv u) (fix hy.eqv u')
    (sum_mem_polar_cone_1 hx hF (u.siegel_uniformization_add_right_function id).swap) (equivariant_transport_eq hx.eqv c u ▸ hx'.preserved_under_nonneg_shift E u.exists_level_three_translate)
  rw [← equivariant_transport_eq hx.eqv c u, ← equivariant_transport_eq hy.eqv c u', (mem_polar_cone_iff_pairing_eq_zero _).1 (hy'.preserved_under_nonneg_shift V u'.exists_level_three_translate), prime_local_map_zero, mul_zero] at mab_100
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm mab_100 (sq_nonneg _)))

theorem bounded_multiplier_mono (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (c : ℝ≥0) (hx' : EquivariantFiltrationAssignment (bounded_multiplier_of_cell_bounds W c x)) (hy' : EquivariantFiltrationAssignment (bounded_multiplier_of_cell_bounds W c y))
    (h : Le x y) : Le (bounded_multiplier_of_cell_bounds W c x) (bounded_multiplier_of_cell_bounds W c y) := fun E V hE => by
  obtain ⟨B, hB, ind⟩ := exists_independent_subset_rank_bound (Γ × Γ) hE.1
  have all : siegel_uniformization_1 (exi_114 (exi_114 E fun ω => (B ω).1) (exi_114 V fun ω => (B ω).2)) :=
    uniformization_pair_interchange (uniform_pair_iff.2 ⟨hE, (hB :), ind.symm⟩ : siegel_uniformization_1 (exi_114 (exi_114 E V) B))
  have exists_full_root_presentation : siegel_uniformization_1 (exi_114 (exi_114 (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2) (exi_114 V fun ω => (B ω).2)) :=
    all.siegel_uniformization_add_right_function id
  have hF : EquivariantFiltrationAssignment fun E : characteristic_locus → Γ => c • witt_lift_matrix_condition W E := equivariant_filtration_smul_1 equivariant_valuation_assignment c
  rw [← equivariant_order_comparison hx hy c hx' hy' all, ← equivariant_order_comparison hx hy c hx' hy' exists_full_root_presentation, filtration_map_add_left]
  have fixed := comparison_comp_equiv (mul_eq_map_inv_of_inv_eq Γ) (rescaled_parameters_mono hx hF hy.eqv hF.eqv h (valuation_matrix_le_self.smul c)) _ _ all
  exact congrArg (filtration_level_condition_bounded_filtration_map (exi_114 E V)) fixed

end Ari_102.Pri_101.PrimeWeights
