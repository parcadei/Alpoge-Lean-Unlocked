module
public import P.RankGluedEqMul_M16932
public import P.CoreHypotheses_M23456

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

def subspace_complexity_filtration (z : M.F) (q : ℕ) : Mri_100 (M.Sub (Fin q)) := coordinate_filtration fun i : Fin q => z.represents_ultralimit_scalar_action (i : ℕ)
def exists_common_integral_basis (z : M.F) (R : ℕ) : M.Sub (Fin (2 * R)) := deriv_eq_sum_of_weighted_sum fun i : Fin (2 * R) => z.step (R - i)

namespace SaturatedSiegelFamilyData
variable (𝔟 : SaturatedSiegelFamilyData M)
def matrix_action_weight (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  Fin_101.eta_100 (M := M) (𝔟.exists_glued_residue_data g (2 * R) ⊓ exists_common_integral_basis z R) - R * 𝔟.exi_111
def estimate_of_single_depth_weight (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ := limUnder atTop fun q : ℕ =>
  (matrix_family_bilinear_form (subspace_complexity_filtration z q) (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q)) - matrix_family_bilinear_form (subspace_complexity_filtration (0 : M.F) q) (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q))) / q
def one_le_valuation_of_integral_ratios (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) : M.Sub Unit :=
  (𝔟.exists_glued_residue_data g (2 * R + 1) ⊓ deriv_eq_sum_of_weighted_sum fun i : Fin (2 * R + 1) =>
    z.step (R - i + if (i : ℕ) < j then 1 else 0)).map (exists_geometric_bound_of_generators K _ j) ⊔ z.step (R - j + 1)
end SaturatedSiegelFamilyData

def SaturatedSiegelFamilyData.matrix_action_value (𝔟 : SaturatedSiegelFamilyData M) (g : Matrix (Fin 2) (Fin 2) K) (c : CoreHypotheses M) : M.Sub Unit :=
  ⨆ j : Fin (2 * c.R + 1), 𝔟.one_le_valuation_of_integral_ratios g c.z c.R j ⊓ c.z'.step (j - c.R)

structure FixedPairDecomposition (M : Fin_101.{0} K) where
  step : ℝ → SaturatedSiegelFamilyData M
  fin : (Set.range step).Finite
  deg : ∀ a, (step a).polynomial_measure_principle
  anti : Antitone step
  left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, step s = step a
  low : ∃ a, step a = SaturatedSiegelFamilyData.const ⊤
  high : ∃ a, step a = SaturatedSiegelFamilyData.const ⊥

namespace FixedPairDecomposition
variable (c c' : FixedPairDecomposition M)
theorem complete_filtration_of_step {L : Type*} [CompleteValuedLattice L] (f : SaturatedSiegelFamilyData M → L) (hf : Monotone f) (ht : f (SaturatedSiegelFamilyData.const ⊤) = ⊤)
    (hb : f (SaturatedSiegelFamilyData.const ⊥) = ⊥) : IsCompleteFiltration fun a => f (c.step a) := by
  obtain ⟨a₀, h₀⟩ := c.low
  obtain ⟨a₁, h₁⟩ := c.high
  refine IsCompleteFiltration.complete_filtration_of_local_constancy (hf.comp_antitone c.anti) (fun a => ?_) ⟨a₀, by simp only [h₀, ht]⟩
    ⟨a₁, by simp only [h₁, hb]⟩
  obtain ⟨ε, hε, h⟩ := c.left a
  exact ⟨ε, hε, fun s hs => congrArg f (h s hs)⟩
theorem binary_row_image_bound (p : K × K) : IsCompleteFiltration fun a => (c.step a).exi_113 p :=
  c.complete_filtration_of_step (SaturatedSiegelFamilyData.exi_113 · p) (fun _ _ h => SaturatedSiegelFamilyData.fiber_bound_mono h p) (SaturatedSiegelFamilyData.const_fiber _ p) (SaturatedSiegelFamilyData.const_fiber _ p)
def exi_113 (p : K × K) : M.F := (c.binary_row_image_bound p).adjoint_sub_eq_smul_imaginary_unit
theorem complete_filtration_of_residue_steps (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : IsCompleteFiltration fun a => (c.step a).exists_glued_residue_data g q :=
  c.complete_filtration_of_step (SaturatedSiegelFamilyData.exists_glued_residue_data · g q) (fun _ _ h => SaturatedSiegelFamilyData.glued_residue_data_le h g q) (by rw [SaturatedSiegelFamilyData.glue_const _ hg, product_top_eq_top])
    (by rw [SaturatedSiegelFamilyData.glue_const _ hg, submodule_sum_bot])
def exists_glued_residue_data (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : Mri_100 (M.Sub (Fin q)) := (c.complete_filtration_of_residue_steps g hg q).adjoint_sub_eq_smul_imaginary_unit
def coefficient_bound_of_algebraic_independence : ℝ := ∫ a, (c.step a).coefficient_bound_of_algebraic_independence
def polynomial_measure_constant : ℝ := limUnder cofinite fun s : K => matrix_family_bilinear_form (c.exi_113 (s, 1)) (c'.exi_113 (s, 1))
def polynomial_measure_constant_1 : ℝ := √(c.polynomial_measure_constant c + c'.polynomial_measure_constant c' - 2 * c.polynomial_measure_constant c')
def matrix_action_weight (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  ∫ a, ((c.step a).matrix_action_weight g z R - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0)
def estimate_of_single_depth_weight (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ :=
  ∫ a, ((c.step a).estimate_of_single_depth_weight g z - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0)
end FixedPairDecomposition

end weighted_atlas_transform
end Ari_102
