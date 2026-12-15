module
public import P.MatrixBoundsOfEntrywiseApprox_M56830
public import P.FinitePolynomialSystemEstimate_M61676
import P.EventuallyLambdaPos_M94976

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

open MetricCone PrimeResidueDistribution
namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)
variable {σ τ : Type} [Fintype σ] [Fintype τ]
theorem square_corner_bounds_eval [DecidableEq σ] {Z : σ → prime_residue_family} {E E'} (h : R.prime_power_residue_family_condition Z E) (h' : R.prime_power_residue_family_condition Z E') (a) :
    S.SquareCornerBounds (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  induction a using Pi.single_induction with
  | zero =>
    refine square_corner_bounds_of_eventually_eq ?_
    filter_upwards [S.moment_bounds_of_normalization, h.1, h'.1] with p hz hu hu'
    rw [PrimeResidueDistribution.zeta_zero hz hu, PrimeResidueDistribution.zeta_zero hz hu']
  | add a b ha hb =>
    refine ((square_corner_bounds_of_eventually_eq ?_).trans (PrimeResidueDistribution.square_bounds_translate ha hb)).trans
      (square_corner_bounds_of_eventually_eq ?_)
    · filter_upwards [S.moment_bounds_of_normalization, h.1] with p hz hu using hz.add _ a b hu
    · filter_upwards [S.moment_bounds_of_normalization, h'.1] with p hz hu using (hz.add _ a b hu).symm
  | single q t =>
    have one := PrimeResidueDistribution.square_corner_bounds_specialization (S := S) (h.comp (PrimeResidueDistribution.only q.1))
      (h'.comp (PrimeResidueDistribution.only q.1)) (Pi.single ((), q.2) t)
    refine ((square_corner_bounds_of_eventually_eq ?_).trans one).trans (square_corner_bounds_of_eventually_eq ?_)
    · filter_upwards [S.moment_bounds_of_normalization, h.1] with p hz hu using PrimeResidueDistribution.single_coordinate_reindex hz hu q t
    · filter_upwards [S.moment_bounds_of_normalization, h'.1] with p hz hu using (PrimeResidueDistribution.single_coordinate_reindex hz hu q t).symm

theorem compatible_valuation_of_single {Z : prime_residue_family} {z} (h : R.locus_weight_bound Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.hom_100 z ∧
    ∀ E, R.prime_power_residue_family_condition (fun _ : Unit => Z) E → S.CompatibleValuationFamily x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, hD, h_loc_16118, mab_100⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, hx⟩ := PrimeResidueDistribution.exists_limit_model_of_coprime_sequences adm h_loc_16118.1 mab_100
  obtain ⟨g, hg⟩ := UltrafilterScale.exists_compatible_translate (Z := fun _ : Unit => L) (Z' := fun _ : Unit => Z) hL.1 h.1
    (UltrafilterScale.prime_residue_bounds.residue_compatible_of_uniformization hL h)
  refine ⟨g • x, (S.functional_smul g x).trans_le ((S.degree_le_height_of_limit_model hx).trans hD), fun E hE => ?_⟩
  have h_loc_2252 := (h_loc_16118.smul hL.1 g).residue_condition_congr hg
  refine ((CompatibleValuationFamily.aeval_preserves_congruence ⟨y, hx, mab_100⟩ g).congr (square_corner_bounds_of_eventually_eq ?_)).congr
    (PrimeResidueDistribution.square_corner_bounds_specialization h_loc_2252 hE _)
  filter_upwards [S.moment_bounds_of_normalization, h_loc_16118.1] with p hz hu using hz.modular_action_equivariance _ _ _ hu

private theorem exists_compatible_valuation_family_2 [DecidableEq σ] {Z : σ → prime_residue_family} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.locus_weight_bound (Z α) (z α)) {E} (hE : R.prime_power_residue_family_condition Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.hom_100 (z q.1)) ∧ S.CompatibleValuationFamily x fun p => S.ζ p (E p) a := by
  induction a using Pi.single_induction with
  | zero =>
    have padic_field_derivation : S.D 0 = 0 := by simpa [MetricConeWithPairing.zero_smul'] using S.density_shift_smul 0 0
    refine ⟨0, by simp [padic_field_derivation], ad_mul_vec_eq_zero_map.congr (square_corner_bounds_of_eventually_eq ?_)⟩
    filter_upwards [S.moment_bounds_of_normalization, hE.1] with p hz hu using (PrimeResidueDistribution.zeta_zero hz hu).symm
  | add a b ha hb =>
    obtain ⟨x, hx, reindex_sum_matrix⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨x ⊞ y, (S.filtration_functional_add x y).trans ?_, (reindex_sum_matrix.box ry).congr (square_corner_bounds_of_eventually_eq ?_)⟩
    · simpa [add_mul, Finset.sum_add_distrib] using add_le_add hx hy
    · filter_upwards [S.moment_bounds_of_normalization, hE.1] with p hz hu using (hz.add _ a b hu).symm
  | single q t =>
    obtain ⟨x, hx, reindex_sum_matrix⟩ := S.compatible_valuation_of_single (h q.1) q.2
    have hq := hE.comp (PrimeResidueDistribution.only q.1)
    refine ⟨t • x, ?_, ((reindex_sum_matrix _ hq).smul t).congr (square_corner_bounds_of_eventually_eq ?_)⟩
    · rw [S.density_shift_smul, Finset.sum_eq_single q
        (fun r _ hr => by rw [Pi.single_eq_of_ne hr, NNReal.coe_zero, zero_mul]) (by simp),
        Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.2
    · filter_upwards [S.moment_bounds_of_normalization, hE.1, hq.1] with p hz hu hu'
      rw [PrimeResidueDistribution.single_coordinate_reindex hz hu q t, ← hz.smul _ t _ hu']
      congr 1
      ext r
      simp [Pi.single_apply]

omit [Fintype σ] in
private theorem local_of_locus_weight {Z : σ → prime_residue_family} (h : ∀ α, ∃ z, R.locus_weight_bound (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).elim fun _ hz => hz.1 () i

private theorem compatible_valuation_family_of_specialization [DecidableEq σ] {Z : σ → prime_residue_family} (l : ∀ α i, Loc (Z α i)) {E} (hE : R.prime_power_residue_family_condition Z E) {a}
    {x : S.X} (hx : S.CompatibleValuationFamily x fun p => S.ζ p (E p) a) : S.CompatibleValuationFamily (S.K Z a) fun p => S.ζ p (E p) a := by
  unfold K
  split_ifs with hc
  · obtain ⟨E', hle_121, hx'⟩ := hc.2.choose_spec
    exact hx'.congr (S.square_corner_bounds_eval (PrimeResidueDistribution.prime_power_residue_mono _ _ hle_121) hE a)
  · exact absurd ⟨l, x, E, PrimeResidueDistribution.prime_power_residue_mono _ _ hE, hx⟩ hc

private theorem eq_zero_of_invariant_kernel {Z : σ → prime_residue_family} (hi : ¬ R.prime_residue_family_condition Z) (a) : S.K Z a = 0 := by
  classical
  unfold K
  split_ifs with hc
  · obtain ⟨-, E, hE, -⟩ := hc.2
    exact absurd ((PrimeResidueDistribution.prime_power_residue_mono _ (Classical.decEq σ) hE).residue_family_of_prime_power hc.1) hi
  · rfl

private theorem pri_109 (g : ProjectiveVarieties_1) : g • (0 : S.X) = 0 := by
  have e : g • ((0 : ℝ≥0) • (0 : S.X)) = (0 : ℝ≥0) • (g • 0) := Subtype.ext (S.projective_action_smul g 0 _)
  rwa [MetricConeWithPairing.zero_smul', MetricConeWithPairing.zero_smul'] at e

theorem compatible_valuation_family_of_residues [DecidableEq σ] {Z : σ → prime_residue_family} (h : ∀ α, ∃ z, R.locus_weight_bound (Z α) z) {E} (hE : R.prime_power_residue_family_condition Z E) (a) :
    S.CompatibleValuationFamily (S.K Z a) fun p => S.ζ p (E p) a := by
  choose z hz using h
  obtain ⟨x, -, hx⟩ := S.exists_compatible_valuation_family_2 hz hE a
  exact S.compatible_valuation_family_of_specialization (fun α i => (hz α).1 () i) hE hx

theorem exists_comb_eq [DecidableEq σ] (Z : σ → prime_residue_family) (h : ∀ α, ∃ z, R.locus_weight_bound (Z α) z) (hi : R.prime_residue_family_condition Z) :
    ∃ c : ConeGramRealization S.X (σ × Fin R.n) (sum_100 σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := UltrafilterScale.exists_prime_power_coordinate_pair (local_of_locus_weight h) hi
  have red := fun a => S.compatible_valuation_family_of_residues h hE a
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · refine (red (a + b)).plane_interpolation_bound (((red a).box (red b)).congr (square_corner_bounds_of_eventually_eq ?_))
    filter_upwards [S.moment_bounds_of_normalization, hE.1] with p hz hu using (hz.add _ a b hu).symm
  · refine (red (t • a)).plane_interpolation_bound (((red a).smul t).congr (square_corner_bounds_of_eventually_eq ?_))
    filter_upwards [S.moment_bounds_of_normalization, hE.1] with p hz hu using (hz.smul _ t a hu).symm
  · exact tendsto_nhds_unique ((red a).tendsto_bilinear_form_1 (red b)) (PrimeResidueDistribution.bilinear_sum_inner_bound hE.1 a b)

theorem restrict_weights_to_embedding (Z : σ → prime_residue_family) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.locus_weight_bound (Z α) z)
    (hi : R.prime_residue_family_condition Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := UltrafilterScale.exists_prime_power_coordinate_pair (local_of_locus_weight h) hi
  refine (S.compatible_valuation_family_of_residues h hE a).plane_interpolation_bound
    ((S.compatible_valuation_family_of_residues (fun β => h (e β)) (hE.comp e) _).congr (square_corner_bounds_of_eventually_eq ?_))
  filter_upwards [S.moment_bounds_of_normalization, hE.1] with p hz hu using (hz.sub _ e a hu ha).symm

theorem smul_kernel_eq (Z : σ → prime_residue_family) (g : ProjectiveVarieties_1) (a) (h : ∀ α, ∃ z, R.locus_weight_bound (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have l := local_of_locus_weight h
  by_cases hi : R.prime_residue_family_condition Z
  · obtain ⟨E, hE⟩ := UltrafilterScale.exists_prime_power_coordinate_pair l hi
    have hs : ∀ α, ∃ z, R.locus_weight_bound (g • Z α) z :=
      fun α => (h α).imp fun _ hz => UltrafilterScale.prime_residue_bounds.smul hz g
    refine ((S.compatible_valuation_family_of_residues h hE a).aeval_preserves_congruence g).plane_interpolation_bound
      ((S.compatible_valuation_family_of_residues hs (hE.smul l g) a).congr (square_corner_bounds_of_eventually_eq ?_))
    filter_upwards [S.moment_bounds_of_normalization, hE.1] with p hz hu using (hz.modular_action_equivariance _ a _ hu).symm
  · have hi' : ¬ R.prime_residue_family_condition fun α => g • Z α := fun h' =>
      hi (h'.residue_condition_of_compatible (fun α i => (l α i).prime_power_lift_condition_reindex (g i)) l (UltrafilterScale.residue_families_compatible_smul l g))
    rw [S.eq_zero_of_invariant_kernel hi, S.eq_zero_of_invariant_kernel hi', S.pri_109]

theorem kernel_eq_of_local_equiv (Z Z' : σ → prime_residue_family) (a) (h : ∀ α, ∃ z, R.locus_weight_bound (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.residue_family_compatible (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  by_cases hi : R.prime_residue_family_condition Z
  · obtain ⟨E, hE⟩ := UltrafilterScale.exists_prime_power_coordinate_pair (local_of_locus_weight h) hi
    exact (S.compatible_valuation_family_of_residues h hE a).plane_interpolation_bound (S.compatible_valuation_family_of_specialization l (hE.residue_condition_congr e) (S.compatible_valuation_family_of_residues h hE a))
  · have hi' : ¬ R.prime_residue_family_condition Z' := fun h' => hi (h'.residue_condition_of_compatible l (local_of_locus_weight h)
      (UltrafilterScale.residue_families_compatible_of_pointwise l (local_of_locus_weight h) fun α => (e α).symm))
    rw [S.eq_zero_of_invariant_kernel hi, S.eq_zero_of_invariant_kernel hi']

theorem distinct_residue_family_estimate [DecidableEq σ] (Z : σ → prime_residue_family) (α γ : σ) (β χ : prime_measure_index_1) (a) (eva_108 : α ≠ γ)
    (h : ∀ α, ∃ z, R.locus_weight_bound (Z α) z) (hi : R.prime_residue_family_condition Z) (hβ : R.finite_family_count_condition β) (h_arg_1194 : R.finite_family_count_condition χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.locus_weight_bound (β • Z α + χ • Z γ) z)
    (hl : ∀ l, norm_kronecker_eq_mul (fun j => a (α, j)) l ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := UltrafilterScale.exists_prime_power_coordinate_pair (local_of_locus_weight h) hi
  have l' : ∀ δ i, Loc (Function.update Z α (β • Z α + χ • Z γ) δ i) := fun δ i => by
    by_cases hδ : δ = α
    · rw [hδ, Function.update_self]
      exact hs.elim fun _ hz => hz.1 () i
    · rw [Function.update_of_ne hδ]
      exact local_of_locus_weight h δ i
  have hle_121 := hE.finite_polynomial_system_estimate (χ := χ) eva_108 hβ h0
  refine (S.compatible_valuation_family_of_specialization l' hle_121 ((S.compatible_valuation_family_of_residues h hE a).congr (square_corner_bounds_of_eventually_eq ?_))).plane_interpolation_bound
    ((S.compatible_valuation_family_of_residues h hE a).congr (square_corner_bounds_of_eventually_eq ?_)) <;>
  · filter_upwards [S.moment_bounds_of_normalization, hE.1, FinitePrimeMeasures.eventually_is_unit_prime_power hβ h0] with p hz hu hb
    exact (hz.finite_polynomial_system_estimate _ a α γ _ _ eva_108 hb hu hl).symm

theorem functional_single_family_le (Z : prime_residue_family) (z) (a : Fin R.n → ℝ≥0) (h : R.locus_weight_bound Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ paired_integrals_eq_diagonal R.n S.κ a * R.hom_100 z := by
  obtain ⟨E, hE⟩ := UltrafilterScale.exists_prime_power_coordinate_pair h.1 (UltrafilterScale.prime_residue_bounds.residue_family_of_bounds h)
  obtain ⟨x, hD, hx⟩ := S.exists_compatible_valuation_family_2 (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.compatible_valuation_family_of_residues (fun _ => ⟨z, h⟩) hE _).plane_interpolation_bound hx]
  refine hD.trans_eq ?_
  rw [Fintype.sum_prod_type, Fintype.sum_unique, paired_integrals_eq_diagonal, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end ResidueDerivationData

end Ari_102.number_field_zeta_condition
