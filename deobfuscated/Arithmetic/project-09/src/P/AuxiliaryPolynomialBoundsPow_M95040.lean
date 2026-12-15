module
public import P.ExistsRelationWithNonzeroConstant_M30539
public import P.ExistsComplementOfEquivariant_M81277
public import P.ExistsValuationAdaptedCoordinates_M49262
import P.ExistsReindexDisjointDependencies_M76533

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} [W.IsDense] (S : DerivationEmbeddingInvariance D) {U : Set ℝ}
  (hU : IsOpen U) (hI : U ⊆ ima_100 p) {lam : ℝ≥0} (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
namespace DerivationEmbeddingInvariance
include hU hI ok

theorem recursive_witt_profile (m : ℕ) (ι : ℕ ↪ ℕ) : FlatNormalSpectralCones m (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) (S.blo_106 (recursive_weight_bound U) lam ι) where
  toNormalizedWeightHypotheses := S.normalized_weight_of_witt_lift ok
  flat := S.additive_pairing_cone_of_witt_image ok
  normal := S.related_images_of_cone ok
  base g := (S.exists_valuation_adapted_coordinates hU hI ok g).1
  residue_condition_1 g := (S.exists_valuation_adapted_coordinates hU hI ok g).2

theorem indexed_lift_measure_bound (m : ℕ) (ι : ℕ ↪ ℕ) : ∃ (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)))
    (φ : Ω.toint_102.Hom W.M.toint_102) (hφ : Fin_101.is_measure_preserving φ),
      ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N :=
  Pri_101.indexed_lift_measure_bound (S.recursive_witt_profile hU hI ok m ι) (S.action_on_indexed_lifts ok) fun l _ hj => S.exists_complement_of_equivariant ok l hj

omit hU hI in
private theorem smul_glued_coordinate {m : ℕ} (ι : ℕ ↪ ℕ) (g : residue_coordinate_space) {a : weighted_polynomial_submodule_of_lattice_pairs p m} (ha : matrix_absolute_value_condition_1 a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change a i) = S.G (recursive_weight_bound U) (m + 1) i (prime_power_lift_condition_reindex g (exists_valuation_comparison_family ι a)) := by
  rw [S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg a i), S.gluing_component_eq_comparison ok.pf ha hi, (S.equivariant_filtration_of_le ok.pf hi).eqv g _ (uniformization_of_residue_condition ha)]

omit hU hI in
private theorem block_witt_pairing_eq_zero {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : WeightedIrreducibilityBounds p m} {N' : WeightedIrreducibilityBounds p m'}
    (hN : weighted_bound_condition N) (hN' : weighted_bound_condition N') : matrix_family_bilinear_form (S.blo_106 (recursive_weight_bound U) lam ι N) (S.blo_106 (recursive_weight_bound U) lam ι' N') = 0 :=
  let ⟨n, _, on⟩ := S.witt_lift_supported_on_prime_indices ok hN
  let ⟨_, _, finset_condition_4⟩ := S.witt_lift_supported_on_prime_indices ok hN'
  bilinear_eq_zero_of_disjoint_support (disjoint_of_disjoint_embedding_ranges h _ _ _ _) n on finset_condition_4

variable [NeZero p]

omit hU hI in
private theorem truncated_valuation_witness {m n : ℕ} (hm : m < n) {L : characteristic_locus → ZMod (p ^ n)} (hL : siegel_uniformization_1 fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (recursive_weight_bound U) (m + 1) (i + 1) (dist_le_of_rare_residue_error p (m + 1) ∘ L) =
      S.exists_simultaneous_valuation_witness (recursive_weight_bound U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.eval_single_eq_coordinate ok.pf hL, ← S.filtration_up_trans (Nat.succ_le_succ hi) hm]

theorem auxiliary_polynomial_bounds_pow {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → characteristic_locus → ZMod (p ^ n))
    (hj : ∀ β, j β < n) (hE : siegel_uniformization_1 fun ω α => E α ω) :
    Nonempty (ResidueMeasureFamily (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) n) (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) j E) := by
  obtain ⟨ι, g, sep, hg⟩ := exists_reindex_disjoint_dependencies hj hE
  choose Ω X φ hφ e using fun β => S.indexed_lift_measure_bound hU hI ok (j β) (ι β)
  have eta_100 : ∀ β, Fin_101.is_measure_preserving ((W.act.hom g).comp (φ β)) := fun β => (hφ β).comp (W.ratio_multiplier_eq g)
  have val : ∀ β N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators _ (eta_100 β Unit) ((X β).ζ N) = g • S.blo_106 (recursive_weight_bound U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  refine ⟨⟨Ω, X, _, eta_100, fun β β' N N' ne hN hN' => ?_, fun β y i hi => ?_, fun β i hi => ?_⟩⟩
  · rw [val β N hN, val β' N' hN', bilinear_form_smul_invariant_1]
    exact S.block_witt_pairing_eq_zero ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
  · rw [val β _ (.inl (homogeneous_base_change_fg _ _)), S.smul_glued_coordinate ok _ g (linear_combination_absolute_value _) (Nat.succ_le_succ hi),
      ← S.truncated_valuation_witness ok (hj β) (uniformization_linear_combination_1 hE β y) hi]
    congr 1
    funext ω
    have Z := congrFun (hg β false) ω
    have X := congrFun (hg β true) ω
    simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
    simp only [exists_valuation_comparison_family, form_add_period, gram_form_smul, gram_single_eq, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      residue_reduction_add (hj β), reduce_prime_pow_mul (hj β), Z, X]
  · rw [val β _ (.inl (homogeneous_base_change_fg _ _)), S.smul_glued_coordinate ok _ g second_absolute_value_condition (Nat.succ_le_succ hi),
      ← S.truncated_valuation_witness ok (hj β) (uniformization_true hE β) hi, exists_valuation_comparison_family, gram_single_eq, ← hg β true, Bool.toNat_true]

theorem exact (n : ℕ) : BlockNormalForm (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) n) (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) where
  pos := ok.pos
  zeta := ⟨_, _, S.moment_bounds_of_normalization ok.pf ok.le⟩
  normal _ a hE := S.related_matrix_images_of_witness ok.pf hE a
  blocks := S.auxiliary_polynomial_bounds_pow hU hI ok

end DerivationEmbeddingInvariance
end Ari_102.Pri_101
