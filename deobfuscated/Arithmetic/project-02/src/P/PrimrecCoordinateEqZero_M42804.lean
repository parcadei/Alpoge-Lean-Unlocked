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
  have both := S.moment_bounds_of_normalization.and (h.1.and h'.1)
  induction a using Pi.single_induction with
  | zero =>
    exact square_corner_bounds_of_eventually_eq (both.mono fun p hp => (zeta_zero hp.1 hp.2.1).trans (zeta_zero hp.1 hp.2.2).symm)
  | add a b ha hb =>
    exact ((square_corner_bounds_of_eventually_eq (both.mono fun p hp => hp.1.add _ a b hp.2.1)).trans (square_bounds_translate ha hb)).trans
      (square_corner_bounds_of_eventually_eq (both.mono fun p hp => (hp.1.add _ a b hp.2.2).symm))
  | single q t =>
    exact ((square_corner_bounds_of_eventually_eq (both.mono fun p hp => single_coordinate_reindex hp.1 hp.2.1 q t)).trans
      (square_corner_bounds_specialization (h.comp (only q.1)) (h'.comp (only q.1)) _)).trans
      (square_corner_bounds_of_eventually_eq (both.mono fun p hp => (single_coordinate_reindex hp.1 hp.2.2 q t).symm))

private theorem compatible_valuation_smul [DecidableEq σ] {Z : σ → prime_residue_family} {E} (hE : R.prime_power_residue_family_condition Z E) {x : S.X} {a}
    (h : S.CompatibleValuationFamily x fun p => S.ζ p (E p) a) (g : ProjectiveVarieties_1) :
    S.CompatibleValuationFamily (g • x) fun p => S.ζ p (fun α => prime_power_lift_condition_reindex (g p.1) (E p α)) a :=
  (h.aeval_preserves_congruence g).congr (square_corner_bounds_of_eventually_eq ((S.moment_bounds_of_normalization.and hE.1).mono fun p hp => hp.1.modular_action_equivariance _ a (g p.1) hp.2))

theorem compatible_valuation_of_single {Z : prime_residue_family} {z} (h : R.locus_weight_bound Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.hom_100 z ∧
    ∀ E, R.prime_power_residue_family_condition (fun _ : Unit => Z) E → S.CompatibleValuationFamily x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, height, hat, mab_100⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, rep⟩ := exists_limit_model_of_coprime_sequences adm hat.1 mab_100
  obtain ⟨g, hg⟩ := UltrafilterScale.exists_compatible_translate hL.1 h.1 (UltrafilterScale.prime_residue_bounds.residue_compatible_of_uniformization hL h)
  refine ⟨g • x, (S.functional_smul g x).trans_le ((S.degree_le_height_of_limit_model rep).trans height), fun E hE => ?_⟩
  exact (S.compatible_valuation_smul hat ⟨y, rep, mab_100⟩ g).congr (S.square_corner_bounds_eval ((hat.smul hL.1 g).residue_condition_congr hg) hE _)

private theorem exists_compatible_valuation_family_2 [DecidableEq σ] {Z : σ → prime_residue_family} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.locus_weight_bound (Z α) (z α)) {E} (hE : R.prime_power_residue_family_condition Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.hom_100 (z q.1)) ∧ S.CompatibleValuationFamily x fun p => S.ζ p (E p) a := by
  have both := S.moment_bounds_of_normalization.and hE.1
  induction a using Pi.single_induction with
  | zero =>
    refine ⟨0, ?_, ad_mul_vec_eq_zero_map.congr (square_corner_bounds_of_eventually_eq (both.mono fun p hp => (zeta_zero hp.1 hp.2).symm))⟩
    simpa using (S.density_shift_smul 0 0).le
  | add a b ha hb =>
    obtain ⟨x, hx, reindex_sum_matrix⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨x ⊞ y, (S.filtration_functional_add x y).trans ((add_le_add hx hy).trans_eq ?_),
      (reindex_sum_matrix.box ry).congr (square_corner_bounds_of_eventually_eq (both.mono fun p hp => (hp.1.add _ a b hp.2).symm))⟩
    simp only [Pi.add_apply, NNReal.coe_add, add_mul (a _ : ℝ), Finset.sum_add_distrib]
  | single q t =>
    obtain ⟨x, hx, reindex_sum_matrix⟩ := S.compatible_valuation_of_single (h q.1) q.2
    refine ⟨t • x, ?_, ((reindex_sum_matrix _ (hE.comp (only q.1))).smul t).congr (square_corner_bounds_of_eventually_eq (both.mono fun p hp => ?_))⟩
    · rw [S.density_shift_smul, Finset.sum_eq_single q (fun r _ hr => by simp [hr]) (by simp), Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.coe_nonneg
    · rw [← single_coordinate_reindex hp.1 hp.2 q 1, ← hp.1.smul _ t _ hp.2, ← Pi.single_smul, smul_eq_mul, mul_one]

omit [Fintype σ] in
private theorem local_of_locus_weight {Z : σ → prime_residue_family} (h : ∀ α, ∃ z, R.locus_weight_bound (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).choose_spec.1 () i

theorem compatible_valuation_family_of_residues [DecidableEq σ] {Z : σ → prime_residue_family} (h : ∀ α, ∃ z, R.locus_weight_bound (Z α) z) {E} (hE : R.prime_power_residue_family_condition Z E) (a) :
    S.CompatibleValuationFamily (S.K Z a) fun p => S.ζ p (E p) a := by
  obtain ⟨x, -, hx⟩ := S.exists_compatible_valuation_family_2 (fun α => (h α).choose_spec) hE a
  unfold K
  split_ifs with good
  · obtain ⟨E', hle_121, red⟩ := good.2.choose_spec
    exact red.congr (S.square_corner_bounds_eval (prime_power_residue_mono _ _ hle_121) hE a)
  · exact absurd ⟨local_of_locus_weight h, x, E, prime_power_residue_mono _ _ hE, hx⟩ good

private theorem eq_zero_of_invariant_kernel {Z : σ → prime_residue_family} (hi : ¬ R.prime_residue_family_condition Z) (a) : S.K Z a = 0 :=
  dite_eq_right fun ⟨l, _, _, hE, _⟩ => hi (@UltrafilterScale.prime_power_residue_family_condition.residue_family_of_prime_power _ _ _ (_) _ _ hE l)

theorem exists_comb_eq [DecidableEq σ] (Z : σ → prime_residue_family) (h : ∀ α, ∃ z, R.locus_weight_bound (Z α) z) (hi : R.prime_residue_family_condition Z) :
    ∃ c : ConeGramRealization S.X (σ × Fin R.n) (sum_100 σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := UltrafilterScale.exists_prime_power_coordinate_pair (local_of_locus_weight h) hi
  have both := S.moment_bounds_of_normalization.and hE.1
  have red := S.compatible_valuation_family_of_residues h hE
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · exact ((red _).congr (square_corner_bounds_of_eventually_eq (both.mono fun p hp => hp.1.add _ a b hp.2))).plane_interpolation_bound
      ((red a).box (red b))
  · exact ((red _).congr (square_corner_bounds_of_eventually_eq (both.mono fun p hp => hp.1.smul _ t a hp.2))).plane_interpolation_bound ((red a).smul t)
  · exact tendsto_nhds_unique ((red a).tendsto_bilinear_form_1 (red b)) (bilinear_sum_inner_bound hE.1 a b)
theorem restrict_weights_to_embedding (Z : σ → prime_residue_family) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.locus_weight_bound (Z α) z)
    (hi : R.prime_residue_family_condition Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := UltrafilterScale.exists_prime_power_coordinate_pair (local_of_locus_weight h) hi
  exact ((S.compatible_valuation_family_of_residues h hE a).congr (square_corner_bounds_of_eventually_eq ((S.moment_bounds_of_normalization.and hE.1).mono fun p hp =>
    hp.1.sub _ e a hp.2 ha))).plane_interpolation_bound (S.compatible_valuation_family_of_residues (fun β => h (e β)) (hE.comp e) _)
theorem smul_kernel_eq (Z : σ → prime_residue_family) (g : ProjectiveVarieties_1) (a) (h : ∀ α, ∃ z, R.locus_weight_bound (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have h' : ∀ α, ∃ z, R.locus_weight_bound (g • Z α) z := fun α => (h α).imp fun z hz => UltrafilterScale.prime_residue_bounds.smul hz g
  by_cases hi : R.prime_residue_family_condition Z
  · obtain ⟨E, hE⟩ := UltrafilterScale.exists_prime_power_coordinate_pair (local_of_locus_weight h) hi
    exact (S.compatible_valuation_smul hE (S.compatible_valuation_family_of_residues h hE a) g).plane_interpolation_bound (S.compatible_valuation_family_of_residues h' (hE.smul (local_of_locus_weight h) g) a)
  · rw [S.eq_zero_of_invariant_kernel hi, S.eq_zero_of_invariant_kernel fun hi' => hi
      (hi'.residue_condition_of_compatible (local_of_locus_weight h') (local_of_locus_weight h) (UltrafilterScale.residue_families_compatible_smul (local_of_locus_weight h) g))]
    have zero : S.projective_action g 0 = 0 := by simpa only [MetricCone.zero_smul'] using S.projective_action_smul g 0 0
    exact Subtype.ext zero
theorem kernel_eq_of_local_equiv (Z Z' : σ → prime_residue_family) (a) (h : ∀ α, ∃ z, R.locus_weight_bound (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.residue_family_compatible (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  have h' : ∀ α, ∃ z, R.locus_weight_bound (Z' α) z := fun α => (h α).imp fun z hz =>
    UltrafilterScale.prime_residue_bounds.residue_condition_of_compatible hz (fun _ => l α) (UltrafilterScale.residue_families_compatible_of_pointwise hz.1 (fun _ => l α) fun _ => e α)
  by_cases hi : R.prime_residue_family_condition Z
  · obtain ⟨E, hE⟩ := UltrafilterScale.exists_prime_power_coordinate_pair (local_of_locus_weight h) hi
    exact (S.compatible_valuation_family_of_residues h hE a).plane_interpolation_bound (S.compatible_valuation_family_of_residues h' (hE.residue_condition_congr e) a)
  · rw [S.eq_zero_of_invariant_kernel hi, S.eq_zero_of_invariant_kernel fun hi' => hi
      (hi'.residue_condition_of_compatible l (local_of_locus_weight h) (UltrafilterScale.residue_families_compatible_of_pointwise (local_of_locus_weight h) l e).symm)]
theorem distinct_residue_family_estimate [DecidableEq σ] (Z : σ → prime_residue_family) (α γ : σ) (β χ : prime_measure_index_1) (a) (eva_108 : α ≠ γ)
    (h : ∀ α, ∃ z, R.locus_weight_bound (Z α) z) (hi : R.prime_residue_family_condition Z) (hβ : R.finite_family_count_condition β) (h_arg_1194 : R.finite_family_count_condition χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.locus_weight_bound (β • Z α + χ • Z γ) z)
    (hl : ∀ l, norm_kronecker_eq_mul (fun j => a (α, j)) l ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := UltrafilterScale.exists_prime_power_coordinate_pair (local_of_locus_weight h) hi
  have h' : ∀ δ, ∃ z, R.locus_weight_bound (Function.update Z α (β • Z α + χ • Z γ) δ) z := fun δ => by
    by_cases hδ : δ = α
    · rwa [hδ, Function.update_self]
    · rw [Function.update_of_ne hδ]
      exact h δ
  refine ((S.compatible_valuation_family_of_residues h' (hE.finite_polynomial_system_estimate eva_108 hβ h0) a).congr (square_corner_bounds_of_eventually_eq ?_)).plane_interpolation_bound (S.compatible_valuation_family_of_residues h hE a)
  filter_upwards [S.moment_bounds_of_normalization, hE.1, FinitePrimeMeasures.eventually_is_unit_prime_power hβ h0] with p hζ hu unit using hζ.finite_polynomial_system_estimate _ a α γ _ _ eva_108 unit hu hl
theorem functional_single_family_le (Z : prime_residue_family) (z) (a : Fin R.n → ℝ≥0) (h : R.locus_weight_bound Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ paired_integrals_eq_diagonal R.n S.κ a * R.hom_100 z := by
  obtain ⟨E, hE⟩ := UltrafilterScale.exists_prime_power_coordinate_pair h.1 (UltrafilterScale.prime_residue_bounds.residue_family_of_bounds h)
  obtain ⟨x, hx, red⟩ := S.exists_compatible_valuation_family_2 (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.compatible_valuation_family_of_residues (fun _ => ⟨z, h⟩) hE _).plane_interpolation_bound red]
  refine hx.trans_eq ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, paired_integrals_eq_diagonal, Finset.sum_mul, mul_assoc]
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
