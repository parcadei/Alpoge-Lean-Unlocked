import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem galois_cyclic_of_single_generator {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    [IsGalois K L] {w : Kˣ} (h : unit_extension_condition K n L {w}) : IsCyclic Gal(L/K) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨α, hα⟩ := h.1 w (Set.mem_singleton w)
  have hw0 : (algebraMap K L (w : K)) ≠ 0 := by
    rw [map_ne_zero]; exact w.ne_zero
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hα
    exact hw0 hα.symm
  have h_mem_2302 : IsPrimitiveRoot (algebraMap K L ζ) n := hζ.map_of_injective (algebraMap K L).injective
  have scaled_root_bound : ∀ β : L, β ^ n = algebraMap K L (w : K) → ∃ c : K, β = algebraMap K L c * α := by
    intro β hβ
    have h1 : (β / α) ^ n = 1 := by
      rw [div_pow, hβ, hα, div_self hw0]
    obtain ⟨i, -, hi⟩ := h_mem_2302.eq_pow_of_pow_eq_one h1
    refine ⟨ζ ^ i, ?_⟩
    rw [map_pow, hi, div_mul_cancel₀ _ hα0]
  have hσ : ∀ σ : Gal(L/K), ∃ c : K, σ α = algebraMap K L c * α := by
    intro σ
    apply scaled_root_bound
    rw [← map_pow, hα, AlgEquiv.commutes]
  let f : Gal(L/K) →* L :=
    { toFun := fun σ => σ α / α
      map_one' := by
        simp only [AlgEquiv.one_apply]
        exact div_self hα0
      map_mul' := by
        intro σ τ
        obtain ⟨c, hc⟩ := hσ τ
        obtain ⟨d, hd⟩ := hσ σ
        simp only [AlgEquiv.mul_apply]
        rw [hc, map_mul, AlgEquiv.commutes, hd]
        field_simp }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro σ hσ1
    have hfix : σ α = α := by
      have : σ α / α = 1 := hσ1
      rwa [div_eq_one_iff_eq hα0] at this
    apply h.2 σ
    rintro β ⟨u, hu, hβ⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    obtain ⟨c, hc⟩ := scaled_root_bound β hβ
    rw [hc, map_mul, AlgEquiv.commutes, hfix]
  exact isCyclic_of_injective_ringHom f hf

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
