module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.DegreeFiltrationFormula_M90104
public import P.LatticeProductComparison_M66684
public import P.BoundAfterSpecialization_M96062
public import P.ExtensionSumIndexSubmodule_M70494
public import P.RatioMultiplierMono_M87874

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102

namespace GaloisGroups

theorem residue_basis_lifts_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι R) :
    (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t).map f = PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (t.map f) := by
  ext i j
  rcases j with j | j
  · simp [PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix]
  · by_cases hij : i = j <;> simp [PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix, Matrix.one_apply, hij]

theorem matrix_image_measure_eq_sub {K : Type} [Field K] {M : Fin_101.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι K) (Λ : M.Sub κ) :
    Fin_101.eta_100 (Λ.exi_108 t) = Fin_101.eta_100 ((⊤ : M.Sub ι).sum_index_submodule Λ) -
      Fin_101.eta_100 (((⊤ : M.Sub ι).sum_index_submodule Λ).map (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t)) := by
  have h1 := Fin_101.weight_eq_map_add_inf_ker (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t) ((⊤ : M.Sub ι).sum_index_submodule Λ)
  have h2 := PrimeMatrixMethods.rank_comparison_eq_multiplier t Λ
  unfold PrimeMatrixMethods.lattice_product_comparison at h2
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem height_bound_of_local_bounds (p : PadicComplexValuation L) {k : ℕ} (E : h.IntegralUnimodularLifts k) (E' : weighted_atlas_transform.Data_1 (h.A.res p.1.P).M k) (hE : E.IsValuationRingSpecialization p E')
    (e : ℕ) (hfin : (h.eval_sum_elim_eq_algebra_map_mul p).local_component_lifting (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R e))
      ((⊤ : h.W.M.Sub (Fin e)).sum_index_submodule (PrimeMatrixMethods.lam E.z E.R)) ≠ ∞) :
    Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e) ≤
      ((h.eval_sum_elim_eq_algebra_map_mul p).local_component_lifting (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R e))
        ((⊤ : h.W.M.Sub (Fin e)).sum_index_submodule (PrimeMatrixMethods.lam E.z E.R))).toReal := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h1 : E.map_111 e = (PrimeMatrixMethods.lam E.z E.R).exi_108 ((block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R e).map (algebraMap (𝓞 L) L)) :=
    degree_filtration_formula (algebraMap (𝓞 L) L) E.toData_1 E.exists_factorial_unit_threshold_of_std E.cast E.one e
  have h2 : E'.map_111 e = (PrimeMatrixMethods.lam E'.z E'.R).exi_108 ((block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E'.R e).map p.1.ι) :=
    degree_filtration_formula p.1.ι E' E.exists_factorial_unit_threshold_of_std hg E.one e
  have hΛ : PrimeMatrixMethods.lam E'.z E.R = (h.res p).red (PrimeMatrixMethods.lam E.z E.R) := by
    unfold PrimeMatrixMethods.lam
    rw [GradedCoefficientSystem.derivative_sum_reduction]
    congr 1
    funext i
    rw [hz]
    simp only [MaskedCoefficientBounds.map_105, GradedCoefficientSystem.map_105, Mri_100.map_filtration_step]
  rw [hR] at h2
  rw [hΛ] at h2
  set t := block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R e
  set Λ := PrimeMatrixMethods.lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).sum_index_submodule Λ
  have hS : (⊤ : (h.A.res p.1.P).M.Sub (Fin e)).sum_index_submodule ((h.res p).red Λ) = (h.res p).red S := by
    rw [(h.res p).scalar_extension_subspace_comparison, GradedCoefficientSystem.reduction_top_1]
  have is_unit_of_matrix_base_change : ((h.res p).red S).map ((PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t).map p.1.ι) ≤
      (h.res p).red (S.map ((PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t).map (algebraMap (𝓞 L) L))) :=
    (h.res p).relation_bound_map_int_matrix _ S
  have hrel : (h.A.res p.1.P).M.rel ((h.res p).red (S.map ((PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t).map (algebraMap (𝓞 L) L))))
      (((h.res p).red S).map ((PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t).map p.1.ι)) ≤ (h.eval_sum_elim_eq_algebra_map_mul p).local_component_lifting (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t) S :=
    (h.res p).integral_matrix_action _ S
  have a1 := matrix_image_measure_eq_sub (t.map p.1.ι) ((h.res p).red Λ)
  have a2 := matrix_image_measure_eq_sub (t.map (algebraMap (𝓞 L) L)) Λ
  rw [hS, ← residue_basis_lifts_map] at a1
  rw [← residue_basis_lifts_map] at a2
  have a3 := (h.res p).eventually_exists_bounded_ratio_multiplier_1 S
  have le_one_sub_inv_mul := (h.res p).eventually_exists_bounded_ratio_multiplier_1 (S.map ((PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t).map (algebraMap (𝓞 L) L)))
  have iterate_two_pow_le_ack := Fin_101.relative_rank_eq_sub is_unit_of_matrix_base_change
  have iterate_ack_le_higher_ack := ENNReal.toReal_mono hfin hrel
  rw [h1, h2]
  linarith

theorem finite_valuation_lift (P : Nat.Primes) {k : ℕ} (E : h.IntegralUnimodularLifts k) (h_le_3234 : h.W.GeneratedSublattice (PrimeMatrixMethods.lam E.z E.R))
    (s : Finset (PadicComplexValuation L)) (hs : ∀ p ∈ s, p.1.P = P) (e : ℕ) (g : PadicComplexValuation L → ℝ)
    (hg : ∀ p ∈ s, ∃ E' : weighted_atlas_transform.Data_1 (h.A.res p.1.P).M k, E.IsValuationRingSpecialization p E' ∧
      g p = Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e)) :
    ∑ p ∈ s, g p ≤
      h.A.prime_subspace_weight P (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (derivation_frame_base_change h.ω (block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R e)))
        (int_102.Sub.sum_index_submodule ⊤ (h.e (PrimeMatrixMethods.ObservableFiltrationHypotheses E.R) (PrimeMatrixMethods.lam E.z E.R))) := by
  set t := block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R e
  set Λ := PrimeMatrixMethods.lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).sum_index_submodule Λ
  have hW : h.A.GeneratedSublattice (int_102.Sub.sum_index_submodule (⊤ : h.A.M.Sub (Fin e × h.D)) (h.e (PrimeMatrixMethods.ObservableFiltrationHypotheses E.R) Λ)) :=
    DenseRationalPlaceSystem.generated_sublattice_combine DenseRationalPlaceSystem.generated_sublattice_top_1 (h.generated_sublattice_restrict_scalars _ h_le_3234)
  have hfin : h.A.local_matrix_error P (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (derivation_frame_base_change h.ω t))
      (int_102.Sub.sum_index_submodule ⊤ (h.e (PrimeMatrixMethods.ObservableFiltrationHypotheses E.R) Λ)) ≠ ∞ :=
    DenseRationalPlaceSystem.prime_bound_sum_ne_top P (h.deg.summable _ _ hW)
  have hA : h.A.local_matrix_error P (derivation_frame_base_change h.ω (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t)) (h.e _ S) =
      h.A.local_matrix_error P (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (derivation_frame_base_change h.ω t)) (int_102.Sub.sum_index_submodule ⊤ (h.e (PrimeMatrixMethods.ObservableFiltrationHypotheses E.R) Λ)) := by
    rw [MatrixReindexing.sum_prod_coordinate_compatibility h.toExt Λ, MatrixReindexing.residue_basis_lifts_base_change]
    exact DenseRationalPlaceSystem.local_matrix_error_reindex P (Equiv.sumProdDistrib (Fin e) (PrimeMatrixMethods.ObservableFiltrationHypotheses E.R) h.D).symm
      (Equiv.refl _) _ _
  have hsum := h.lift_eq_sum_outer_products P s hs (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t) S
  rw [hA] at hsum
  have eva_108 : ∀ p ∈ s, (h.eval_sum_elim_eq_algebra_map_mul p).local_component_lifting (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t) S ≠ ∞ := fun p hp =>
    ne_top_of_le_ne_top hfin ((Finset.single_le_sum (fun _ _ => zero_le) hp).trans hsum)
  rw [DenseRationalPlaceSystem.matrix_weight_eq_to_real]
  calc ∑ p ∈ s, g p ≤ ∑ p ∈ s, ((h.eval_sum_elim_eq_algebra_map_mul p).local_component_lifting (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t) S).toReal := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨E', hle_121, hgp⟩ := hg p hp
        rw [hgp]
        exact height_bound_of_local_bounds h p E E' hle_121 e (eva_108 p hp)
    _ = (∑ p ∈ s, (h.eval_sum_elim_eq_algebra_map_mul p).local_component_lifting (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix t) S).toReal := (ENNReal.toReal_sum eva_108).symm
    _ ≤ _ := ENNReal.toReal_mono hfin hsum

end GaloisGroups

end com_125.Field
