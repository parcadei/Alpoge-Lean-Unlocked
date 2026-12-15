module

public import P.ExistsRescaledParameterBounds_M77223
import P.EventuallyNormSubFderivLeSecondVariabl_M36795

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeWeights
open _root_.Ari_102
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
  ⟨fun g E hE => by rw [smul_comm, hx.eqv g E hE], fun E hE => (hx.preserved_under_nonneg_shift E hE).smul c⟩

variable [W.IsDense] {x y : (characteristic_locus → Γ) → W.M.F}
theorem equivariant_order_comparison (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (c : ℝ≥0) (hx' : EquivariantFiltrationAssignment (bounded_multiplier_of_cell_bounds W c x))
    (hy' : EquivariantFiltrationAssignment (bounded_multiplier_of_cell_bounds W c y)) {E E' V V' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 (exi_114 E E') (exi_114 V V'))) :
    filtration_level_condition_bounded_filtration_map (exi_114 E V) ((x E' ⊞₂ c • witt_lift_matrix_condition W fun ω => E ω + E' ω) ⊞₂
      (y V' ⊞₂ c • witt_lift_matrix_condition W fun ω => V ω + V' ω)) = bounded_multiplier_of_cell_bounds W c x E ⊞₂ bounded_multiplier_of_cell_bounds W c y V := by
  have part : ∀ {A A' : characteristic_locus → Γ} {z : (characteristic_locus → Γ) → W.M.F}, EquivariantFiltrationAssignment z → siegel_uniformization_1 (exi_114 A A') →
      (fun u => mem_polar_cone_1 u ∧ bou_100 (exi_114 A A') u) (z A' ⊞₂ c • witt_lift_matrix_condition W fun ω => A ω + A' ω) :=
    fun {A A' z} hz u =>
      have t : siegel_uniformization_1 (exi_114 A' fun ω => A ω + A' ω) := u.comp (uniform_fibers_of_equiv (mul_eq_map_inv_of_inv_eq Γ).toEquiv)
      ⟨sum_mem_polar_cone_1 hz (equivariant_filtration_smul_1 equivariant_valuation_assignment c) t, ((rescaled_bounds_eqv hz.eqv (equivariant_filtration_smul_1 equivariant_valuation_assignment c).eqv).exists_base_coordinates_of_galois_stable_line t).mono
        (observable_relation_comp_1 (fun p : Γ × Γ => (p.2, p.1 + p.2)) _)⟩
  have bound := polar_comparison_of_indep h.alg_100 (observable_relation_prime_power_zero_one E E') (observable_relation_prime_power_zero_one V V') (part hx h.exists_level_three_translate).2
    (part hy h.snd).2 (part hx h.exists_level_three_translate).1 (equivariant_transport_eq hx.eqv c h.exists_level_three_translate ▸ hx'.preserved_under_nonneg_shift E h.exists_level_three_translate.exists_level_three_translate)
  rw [← equivariant_transport_eq hx.eqv c h.exists_level_three_translate, ← equivariant_transport_eq hy.eqv c h.snd,
    (mem_polar_cone_iff_pairing_eq_zero _).1 (hy'.preserved_under_nonneg_shift V h.snd.exists_level_three_translate)] at bound
  simpa using bound

theorem bounded_multiplier_mono (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) (c : ℝ≥0) (hx' : EquivariantFiltrationAssignment (bounded_multiplier_of_cell_bounds W c x))
    (hy' : EquivariantFiltrationAssignment (bounded_multiplier_of_cell_bounds W c y)) (h : Le x y) : Le (bounded_multiplier_of_cell_bounds W c x) (bounded_multiplier_of_cell_bounds W c y) := fun E V h_le_6567 => by
  have F := equivariant_filtration_smul_1 equivariant_valuation_assignment (W := W) (Γ := Γ) c
  obtain ⟨B, hB, ind⟩ := exists_independent_subset_rank_bound (Γ × Γ) h_le_6567.1
  have all : siegel_uniformization_1 (exi_114 (exi_114 E fun ω => (B ω).1) (exi_114 V fun ω => (B ω).2)) :=
    uniformization_pair_interchange (uniform_pair_iff.2 ⟨h_le_6567, hB, ind.symm⟩ : siegel_uniformization_1 (exi_114 (exi_114 E V) B))
  have exists_full_root_presentation : siegel_uniformization_1 (exi_114 (exi_114 (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2)
    (exi_114 V fun ω => (B ω).2)) := all.siegel_uniformization_add_right_function id
  have step := comparison_comp_equiv (mul_eq_map_inv_of_inv_eq Γ) (rescaled_parameters_mono hx F hy.eqv F.eqv h (valuation_matrix_le_self.smul c)) _ _ all
  simp only [exists_rescaled_parameter_bounds, Function.comp_def, mul_eq_map_inv_of_inv_eq, AddEquiv.coe_mk, Equiv.coe_fn_mk] at step
  rw [← equivariant_order_comparison hx hy c hx' hy' all, ← equivariant_order_comparison hx hy c hx' hy' exists_full_root_presentation, filtration_map_add_left]
  exact congrArg (filtration_level_condition_bounded_filtration_map (exi_114 E V)) step

end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeWeights
