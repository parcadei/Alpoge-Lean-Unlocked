module
public import P.ThetaTripleProfileSmul_M14186
public import P.AffineRelationSystem_M23717
import P.EnergyGapLePerturbedNormSq_M86633
import P.FiniteModificationOfElimination_M56548
import P.SumCharacterMap_M52599

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime]

theorem NormalizedWeightHypotheses.residue_distance_estimate {M : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {ζ : WeightedIrreducibilityBounds p m → M.F} (h : NormalizedWeightHypotheses m κ ζ)
    (g : fib_100 p m) :
    isi_100 (linear_relation_space p (projective_residue_finset p) (theta_triple_profile (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0})) (ζ (fiber_residue_data g 1))
      (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1})))) ^ 2 ≤ (8 * m + 5) * κ ∧
    isi_100 (linear_relation_space p (projective_residue_finset p) (theta_triple_profile (ζ (fiber_residue_data g 0)) (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 + PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1}))
      (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1})))) ^ 2 ≤ (8 * m + 5) * κ ∧
    ∀ s, isi_100 (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1}) ⊞₂ ζ (fiber_residue_data g s)) ^ 2 =
      (8 * m + 5) * κ :=
  ⟨PrimeResidueMeasure_1.theta_relation_square_bound g h, PrimeResidueMeasure_1.projective_relation_square_bound g h, PrimeResidueMeasure_1.local_test_square_identity g h⟩

variable {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} [W.IsDense] (S : DerivationEmbeddingInvariance D) {U : Set ℝ} (hU : IsOpen U)
  (hI : U ⊆ ima_100 p)
include hU hI

theorem DerivationEmbeddingInvariance.siegel_residue_estimate {X Y : characteristic_locus → ZMod (p ^ (m + 1))} (hE : siegel_uniformization_1 (exi_114 X Y)) (s : ZMod p) :
    let x := S.G (recursive_weight_bound U) (m + 1) (m + 1)
    let y := S.G (recursive_weight_bound U) (m + 1) m
    let h := linear_relation_space p (projective_residue_finset p) (reduction_pair_map x y X Y)
    let h' := linear_relation_space p (projective_residue_finset p) (residue_endpoint_data x y X Y)
    ∀ ξ, ξ = h ∨ ξ = h' ∨ ξ = Had_100.mid h h' →
      (8 * m + 5) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) ≤ matrix_family_bilinear_form (weighted_atlas_transform.TranscendentalParameter.exi_113 ξ (exists_intermediate_field_with_indep_generators p s)) (paired_residue_value_1 x y X Y s) := by
  intro x y h h' ξ hξ
  refine PrimeResidueMeasure_1.projective_filtration_relation_bound hE S s hU hI fun η l hl hw => ?_
  obtain ⟨hA, hB⟩ := PrimeResidueMeasure_1.projective_filtration_residue_bound S hE ((residue_comparison_of_window_subset (hw.trans hI)).smul _)
    (residue_comparison_of_measurable_subset hU.measurableSet hI) (PrimeResidueMeasure_1.centered_profile_le_recursive_bound hw)
  have hB' : isi_100 (linear_relation_space p (projective_residue_finset p) (PrimeResidueMeasure_1.projective_filtration_family S (PrimeResidueMeasure_1.tendsto_centered_value_log η l) X Y)) ^ 2 ≤
      matrix_family_bilinear_form (linear_relation_space p (projective_residue_finset p) (PrimeResidueMeasure_1.projective_filtration_family S (PrimeResidueMeasure_1.tendsto_centered_value_log η l) X Y)) h' := by
    rw [(PrimeResidueMeasure_1.finite_modification_of_elimination hE S hl (hw.trans hI)).1]; exact hB
  rcases hξ with e | e | e <;> rw [e]
  exacts [hA, hB', PrimeResidueMeasure_1.le_bilinear_form_midpoint hA hB']

omit hU hI in
private theorem DerivationEmbeddingInvariance.block_witt_lift_span {γ : ℝ → ℝ≥0} (hγ : InseparableResidueComparison p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {a : weighted_polynomial_submodule_of_lattice_pairs p m}
    (ha : matrix_absolute_value_condition_1 a) :
    S.blo_106 γ lam ι (.span _ {a}) = S.G γ (m + 1) (m + 1) (exists_valuation_comparison_family ι a) := by
  rw [S.submodule_constructions_eq_of_fg (Submodule.fg_span_singleton a), ← gluing_at_succ, S.gluing_component_eq_comparison hγ ha le_rfl]

omit hU hI in
private theorem DerivationEmbeddingInvariance.residue_comparison_successor {γ : ℝ → ℝ≥0} (hγ : InseparableResidueComparison p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : fib_100 p m) {j : ℕ}
    (hj : j ≤ m + 1) : S.blo_106 γ lam ι (exists_rational_shift_diagonal g ![m + 1, j]) =
      S.G γ (m + 1) (m + 1) (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0)) ⊞₂
        S.G γ (m + 1) j (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1)) := by
  have hj' : ∀ l, (![m + 1, j] : Fin 2 → ℕ) l ≤ m + 1 := fun l => by fin_cases l <;> simp [hj]
  rw [S.submodule_constructions_eq_of_fg (shift_diagonal_fg g _), S.eval_rational_shift hγ hj', DerivationEmbeddingInvariance.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport, sum_univ_fin_two]
  rfl

omit hU hI in
private theorem DerivationEmbeddingInvariance.valuation_comparison_expansion {γ : ℝ → ℝ≥0} (hγ : InseparableResidueComparison p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : fib_100 p m)
    (s : ZMod (p ^ (m + 1))) :
    S.blo_106 γ lam ι (fiber_residue_data g s) =
      S.G γ (m + 1) (m + 1) (fun ω => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0) ω + s * exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1) ω) ⊞₂
        S.G γ (m + 1) m (exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1)) ∧
    S.blo_106 γ lam ι (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 + s • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1}) =
      S.G γ (m + 1) (m + 1) fun ω => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0) ω + s * exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1) ω := by
  obtain ⟨g', h0, h1, he⟩ := exists_diagonal_residue_shift g s
  have hf : exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g' 0) =
      fun ω => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0) ω + s * exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1) ω := by
    rw [h0]; simp only [exists_valuation_comparison_family, form_add_period, gram_form_smul]
  constructor
  · rw [he, S.residue_comparison_successor hγ lam ι g' m.le_succ, hf, h1 1 one_ne_zero]
  · rw [← h0, S.block_witt_lift_span hγ lam ι (local_fraction_spec g' 0), hf]

theorem DerivationEmbeddingInvariance.exists_valuation_adapted_coordinates {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (g : fib_100 p m) :
    let ζ := S.blo_106 (m := m) (recursive_weight_bound U) lam ι
    linear_relation_space p (projective_residue_finset p)
        (theta_triple_profile (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0})) (ζ (fiber_residue_data g 1)) (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1}))) =
      linear_relation_space p (projective_residue_finset p) (theta_triple_profile (ζ (fiber_residue_data g 0)) (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 + PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1}))
        (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1}))) ∧
    ∀ s : ZMod p,
      finite_point_modification p (projective_residue_finset p)
          (theta_triple_profile (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0})) (ζ (fiber_residue_data g 1)) (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1})))
          (exists_intermediate_field_with_indep_generators p s) =
        ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1}) ⊞₂ ζ (fiber_residue_data g s.val) := by
  intro ζ
  have hγ := ok.pf
  have core := (S.normalized_weight_of_witt_lift (ι := ι) ok).residue_distance_estimate g
  have eL := (S.valuation_comparison_expansion hγ lam ι g 1).2
  rw [one_smul] at eL
  simp only [ζ, eL, span_pair_unimodular, S.residue_comparison_successor hγ lam ι g le_rfl, S.block_witt_lift_span hγ lam ι (local_fraction_spec g _),
    fun s => (S.valuation_comparison_expansion hγ lam ι g s).1, one_mul, zero_mul, add_zero] at core ⊢
  obtain ⟨n746359, power_bounds_of_rank_le, h_ne_212⟩ := core
  have lc := S.siegel_residue_estimate hU hI (X := exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0)) (Y := exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1))
    (FiniteMeasureModels.siegel_uniformization_comp_equiv (uniformization_of_basis_images (ι := ι) g 2) (finTwoArrowEquiv _))
  simp only [reduction_pair_map, residue_endpoint_data, paired_residue_value_1] at lc
  have fib (s : ZMod p) ξ hξ (hn : isi_100 ξ ^ 2 ≤ _) := PrimeResidueMeasure_1.eq_of_pairing_bounds
    (by rw [weighted_atlas_transform.TranscendentalParameter.integrality_invariant_under_modification_1]; exact hn.trans (h_ne_212 _).ge) ((h_ne_212 _).trans_le (lc s ξ hξ))
  refine ⟨PrimeResidueMeasure_1.eq_of_midpoint_extremal n746359 power_bounds_of_rank_le ?_, fun s => by rw [← finite_fiber_map_eq_modification p, fib s _ (.inl rfl) n746359]⟩
  rw [← weighted_atlas_transform.TranscendentalParameter.integrality_invariant_under_modification_1 _ (exists_intermediate_field_with_indep_generators p ((0 : ZMod p) : OnePoint (ZMod p))),
    fib 0 _ (.inr (.inr rfl)) (PrimeResidueMeasure_1.midpoint_sq_le n746359 power_bounds_of_rank_le)]
  exact (h_ne_212 _).ge

end Ari_102.Pri_101
