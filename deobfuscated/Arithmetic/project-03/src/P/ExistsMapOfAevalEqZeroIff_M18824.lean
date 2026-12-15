import Mathlib

namespace int_106.GeometricLimits

variable {F R : Type} [Field F] [CommRing R] [Algebra F R] [Algebra F ℂ]

noncomputable scoped instance : TopologicalSpace (R →ₐ[F] ℂ) :=
  .induced (fun (w : R →ₐ[F] ℂ) (a : R) => w a) inferInstance

theorem exists_map_of_aeval_eq_zero_iff : Topology.IsEmbedding fun (w : R →ₐ[F] ℂ) (a : R) => w a :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

theorem continuous_algebra_hom_eval (a : R) : Continuous fun w : R →ₐ[F] ℂ => w a :=
  (continuous_apply a).comp exists_map_of_aeval_eq_zero_iff.continuous

theorem tendsto_iff_rel_sum_tendsto_zero {α : Type} {l : Filter α} {w : α → R →ₐ[F] ℂ} {o : R →ₐ[F] ℂ} :
    Filter.Tendsto w l (nhds o) ↔ ∀ a, Filter.Tendsto (fun t => w t a) l (nhds (o a)) :=
  exists_map_of_aeval_eq_zero_iff.tendsto_nhds_iff.trans tendsto_pi_nhds

end int_106.GeometricLimits
