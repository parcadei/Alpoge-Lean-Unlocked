module
public import P.GeneratedCotangentOfHomogeneousSystem_M31510
public import P.AddTwoLeMajorant_M48481

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField IsDedekindDomain GeneratedCotangent_1

theorem iterated_reconstruction_weight_le {G G' : ℕ → ℕ} (blo_104 : w_arith.V.EffectiveForm_1.theta_locus_at 4 G G') (g j : ℕ) (hj : j ≤ g + 1) :
    cubic_scaled_iterate_bound G ((EffectiveForm_1.sequence_bound_2 (EffectiveForm_1.iterated_growth G))^[j] (EffectiveForm_1.local_reconstruction_weight g)) ≤ G' g := by
  have h := (iterated_weight_bound blo_104 g 0 j hj).1
  simp only [w_arith.V.EffectiveForm_1.faltings_coset_bound, add_zero] at h
  refine le_trans ?_ h
  unfold cubic_scaled_iterate_bound EffectiveForm_1.iterate_growth_size_bound
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem HomogeneousCoefficientSystem.coordinate_height_nonneg {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousCoefficientSystem ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) : 0 ≤ ω.filtered_finite_place_log_norm_sum z :=
  finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg <| by
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le

end Corollaries_1.LogCotangent_1
