module

public import P.ClosedFlatFamily_M82827

@[expose] public section

noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V : Type} [Fintype V]

def block_angle_weight (θ : ℝ) (p : double_block_equiv) : ℝ := p 0 * Real.cos θ + p 1 * Real.sin θ

def ultrametric_theta_torsion_criterion (K : Set double_block_equiv) (θ : ℝ) : ℝ := sSup (block_angle_weight θ '' K)

def witt_lift_binary_variable_weight (K : Set double_block_equiv) : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, ultrametric_theta_torsion_criterion K θ) / 2

def configuration_weight_1 (y : V → double_block_equiv) : ℝ := (∫ θ in (0 : ℝ)..Real.pi, ultrametric_theta_torsion_criterion (Set.range y) θ) / 2

def configuration_size (y : V → double_block_equiv) : ℝ := (∫ θ in Real.pi..2 * Real.pi, ultrametric_theta_torsion_criterion (Set.range y) θ) / 2

end Ari_102.FiniteConfigurations
