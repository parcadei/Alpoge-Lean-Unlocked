module
public import P.HasModularExpansion_M72242

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

theorem map_residue_power_series (σ : ℂ ≃+* ℂ) (p a : ℕ) (w : ℂ) :
    PowerSeries.map (σ : ℂ →+* ℂ) (residue_power_series p a w) = residue_power_series p a (σ w) := by
  ext N
  simp only [PowerSeries.coeff_map, residue_power_series, PowerSeries.coeff_mk, map_add, map_sub, map_sum,
    map_mul, map_natCast, apply_ite (σ : ℂ →+* ℂ), map_pow, map_inv₀, map_div₀, map_one, map_ofNat,
    map_zero, RingHom.coe_coe]

end Corollaries_1
