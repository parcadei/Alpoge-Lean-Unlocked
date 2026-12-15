module
public import P.AuxiliarySizeBounds_M77306
import P.PrimePowerLiftConditionReindex_M74183
import P.ObservableRelationTrans_M08247

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section

namespace com_125.Field.IntegralBasisPrimeParameters.GaloisExtension_1
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem finite_group_coordinate_comparison {Γ₁ Γ₂ h_arg_11239 h_arg_3606 : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype h_arg_11239] [Fintype h_arg_3606]
    [AddCommGroup Γ₁] [AddCommGroup Γ₂] [AddCommGroup h_arg_11239] [AddCommGroup h_arg_3606] {N : ℕ}
    (A : characteristic_locus → Γ₁) (B : characteristic_locus → Γ₂) (C : characteristic_locus → h_arg_11239) (admissible_parameter_pair : ℕ → characteristic_locus → h_arg_11239) (hypersurface_coefficient_family : ℕ → characteristic_locus → h_arg_3606)
    (h : siegel_uniformization_1 fun ω => (A ω, B ω, C ω, fun i : Fin N => (admissible_parameter_pair i ω, hypersurface_coefficient_family i ω))) (j : ℕ) (hj : j < N) :
    siegel_uniformization_1 fun ω => (A ω, B ω, admissible_parameter_pair j ω, fun i : Fin 0 => (admissible_parameter_pair i ω, hypersurface_coefficient_family i ω)) := by
  let f := AddMonoidHom.mk' (fun x : Γ₁ × Γ₂ × h_arg_11239 × (Fin N → h_arg_11239 × h_arg_3606) =>
      ((x.1, x.2.1, (x.2.2.2 ⟨j, hj⟩).1, fun i : Fin 0 => i.elim0) : Γ₁ × Γ₂ × h_arg_11239 × (Fin 0 → h_arg_11239 × h_arg_3606)))
    (fun x y => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => i.elim0))))
  have hf : Function.Surjective f := by
    intro y
    refine ⟨(y.1, y.2.1, 0, Function.update 0 ⟨j, hj⟩ (y.2.2.1, 0)), ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Subsingleton.elim _ _)))
    simp [f]
  have h2 := h.comp (prime_condition_of_surjective f hf)
  convert h2 using 1
  funext ω
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))

end com_125.Field.IntegralBasisPrimeParameters.GaloisExtension_1

namespace com_125.Field.IntegralBasisPrimeParameters
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

theorem siegel_uniformization_empty_family (j : ℕ) (hj : j < G.N) :
    siegel_uniformization_1 fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.admissible_parameter_pair j ω, fun i : Fin 0 => (G.admissible_parameter_pair i ω, G.hypersurface_coefficient_family i ω)) :=
  GaloisExtension_1.finite_group_coordinate_comparison _ G.Z G.R G.admissible_parameter_pair G.hypersurface_coefficient_family G.eventually_norm_sub_fderiv_le_second_variable j hj

def galois_auxiliary_size_step (j : ℕ) (hj : j < G.N) : IntegralBasisPrimeParameters b c where
  q₀ := G.q₀
  e := G.e
  n := G.n
  N := 0
  B₀ := G.B₀
  R' := G.R'
  galois_action_eq := G.galois_action_eq
  galois_map_eq := G.galois_map_eq
  π := G.π
  prime_weight_2 := G.prime_weight_2
  law := G.law
  one_le_exponent := G.one_le_exponent
  one_le_value := G.one_le_value
  norm_embedding_le_mul_height_of_ne_zero := G.norm_embedding_le_mul_height_of_ne_zero
  le_u := G.le_u
  scaled_prime_power_le := G.scaled_prime_power_le
  prime_pow_dvd := G.prime_pow_dvd
  X := G.X
  Z := G.Z
  R := G.admissible_parameter_pair j
  admissible_parameter_pair := G.admissible_parameter_pair
  hypersurface_coefficient_family := G.hypersurface_coefficient_family
  eventually_norm_sub_fderiv_le_second_variable := G.siegel_uniformization_empty_family j hj

theorem uniformization_of_lt_length {k : ℕ} (hk : k < G.n) : siegel_uniformization_1 (G.X k) :=
  NumberFieldResidues_1.uniformization_of_lt G hk

end com_125.Field.IntegralBasisPrimeParameters

namespace com_125.Field.IntegralBasisPrimeParameters
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxiliarySizeBounds.galois_auxiliary_size_step {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset} {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset}
    {p₀ : PadicComplexValuation L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (h : G.AuxiliarySizeBounds w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (j : ℕ) (hj : j < G.N) :
    (G.galois_auxiliary_size_step j hj).AuxiliarySizeBounds w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ :=
  ⟨h.log_terms_le_fractional_powers, h.base_prime_eq, h.galois_compatibility_2, h.modulus_le_two_mul_pow, h.scale_error_le_fourth_pow, h.card_le, h.prime_power_scale_le, h.residue_condition, h.exists_uniform_witt_lifts, h.scaled_product_le_1, h.size_le, h.parameter_pos_2,
    h.share, h.residue_condition_2, h.one_le_power, h.prime_residue_compatibility_2, h.prime_power_condition, h.galois_scale_eq, h.galois_scale_le_max⟩

end com_125.Field.IntegralBasisPrimeParameters
