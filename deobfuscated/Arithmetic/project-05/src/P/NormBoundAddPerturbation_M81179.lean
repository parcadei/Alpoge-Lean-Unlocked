module

public import P.Full_M02596
import P.ExistsBallEventuallyRegular_M93692
import P.WeightedNormMulLe_M74089

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 ConfigurationIndex
set_option warn.classDefReducibility false
universe u

section analytic_measure_bound
variable (P : ConfigurationMeasureData) {f : prime_measure_space_type prime_measure_index} (hf : DominatedFunctional configuration_space.EventualResidueModel P.J f) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {v : Matrix ρ κ ℤ} (wed_100 : integer_matrix_condition_4 v) (β : κ → ℝ)
include hf wed_100

private theorem norm_bound_add_perturbation {I I' : Finset prime_measure_index} (hd : Disjoint I I') {a b : κ → configuration_space prime_measure_index}
    (ha : ∀ i, (a i).FiniteLeftContinuousFiltration I) (hb : ∀ i, (b i).FiniteLeftContinuousFiltration I') :
    |f ⟨v, fun i => (a i).add (b i), β⟩ - f ⟨v, a, β⟩| ≤ ∑ i, (b i).norm := by
  have plus : ∀ i, (a i).EventualResidueModel := fun i => ⟨I, ha i⟩
  have h_loc_5882 : ∀ i, ((a i).add (b i)).EventualResidueModel := fun i => ⟨_, (ha i).add (hb i) hd⟩
  have dist_eq : ∀ i, dist (P.F (a i)) (P.F ((a i).add (b i))) = (b i).norm := fun i => by
    rw [P.add I I' _ _ (ha i) (hb i) hd, dist_add_right_1, (P.rep.projection_coloring_eq eventual_residue_model_closure P.model ⟨I', hb i⟩).2]
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · refine (hf.functional_sub_le_of_replacement eventual_residue_model_closure P.model ⟨v, fun i => (a i).add (b i), β⟩ a ⟨h_loc_5882, wed_100⟩ plus).trans
      (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq, dist_comm]
    exact P.rep.bound_of_finite_agreement eventual_residue_model_closure P.model (h_loc_5882 i) (plus i)
  · refine (hf.functional_sub_le_of_replacement eventual_residue_model_closure P.model ⟨v, a, β⟩ _ ⟨plus, wed_100⟩ h_loc_5882).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq]
    exact P.rep.bound_of_finite_agreement eventual_residue_model_closure P.model (plus i) (h_loc_5882 i)

private theorem combine_witt_certificates {m : ℕ} {I : Fin m → Finset prime_measure_index} {A A' : Type} [DecidableEq A] [DecidableEq A']
    (𝓕 : witt_homogeneous_certificate I A) (𝓖 : witt_homogeneous_certificate I A') {t : Finset A} (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a)
    {x : κ → Fin m → configuration_space prime_measure_index} (hx : ∀ i j, (x i j).FiniteLeftContinuousFiltration (I j))
    (total : ∀ i, (𝓕.exists_ball_eventually_regular 𝓕.s (x i)).norm = (𝓖.exists_ball_eventually_regular 𝓖.s (x i)).norm) :
    |f ⟨v, fun i => 𝓕.exists_ball_eventually_regular 𝓕.s (x i), β⟩ - f ⟨v, fun i => 𝓖.exists_ball_eventually_regular 𝓖.s (x i), β⟩| ≤
      2 * ∑ i, (𝓕.exists_ball_eventually_regular (𝓕.s \ t) (x i)).norm := by
  obtain ⟨g, exists_polynomial_lift_with_support, hg⟩ := 𝓕.exists_admissible_permutation 𝓖 ht inj mem hj hw
  have on := fun i => 𝓕.finite_filtration_bi_union (hx i) ht
  have finset_condition_4 := fun i => 𝓖.finite_filtration_bi_union (hx i) mem
  have off := fun i => 𝓕.finite_filtration_bi_union (hx i) (Finset.sdiff_subset (t := t))
  have h_ne_zero_723 := fun i => 𝓖.finite_filtration_bi_union (hx i) (Finset.sdiff_subset (t := t.image e))
  have matched : f ⟨v, fun i => 𝓖.exists_ball_eventually_regular (t.image e) (x i), β⟩ = f ⟨v, fun i => 𝓕.exists_ball_eventually_regular t (x i), β⟩ := by
    simpa only [DerivationEmbeddingInvariance.transform_theta_relations, fun i => hg (x i) (hx i)] using
      hf.exists_bihomogeneous_coordinates.move ⟨v, fun i => 𝓕.exists_ball_eventually_regular t (x i), β⟩ g ⟨fun i => ⟨_, on i⟩, wed_100⟩ exists_polynomial_lift_with_support
  have com_108 : ∀ i, (𝓖.exists_ball_eventually_regular (𝓖.s \ t.image e) (x i)).norm = (𝓕.exists_ball_eventually_regular (𝓕.s \ t) (x i)).norm := fun i => by
    have sq := congrArg (· ^ 2) (total i)
    simp only [𝓕.configuration_split_add ht, 𝓖.configuration_split_add mem] at sq
    rw [configuration_space.norm_add_sq_of_disjoint (on i) (off i) (𝓕.disjoint_bi_union_complement ht),
      configuration_space.norm_add_sq_of_disjoint (finset_condition_4 i) (h_ne_zero_723 i) (𝓖.disjoint_bi_union_complement mem), ← hg (x i) (hx i),
      configuration_space.EventualResidueModel.norm_move ⟨_, on i⟩ exists_polynomial_lift_with_support, add_right_inj] at sq
    exact (sq_eq_sq₀ (configuration_space.place_norm_nonneg _) (configuration_space.place_norm_nonneg _)).1 sq.symm
  have left := norm_bound_add_perturbation P hf wed_100 β (𝓕.disjoint_bi_union_complement ht) on off
  have right := norm_bound_add_perturbation P hf wed_100 β (𝓖.disjoint_bi_union_complement mem) finset_condition_4 h_ne_zero_723
  simp only [← 𝓕.configuration_split_add ht, ← 𝓖.configuration_split_add mem, matched, com_108] at left right
  rw [abs_sub_comm] at right
  linarith [abs_sub_le (f ⟨v, fun i => 𝓕.exists_ball_eventually_regular 𝓕.s (x i), β⟩) (f ⟨v, fun i => 𝓕.exists_ball_eventually_regular t (x i), β⟩)
    (f ⟨v, fun i => 𝓖.exists_ball_eventually_regular 𝓖.s (x i), β⟩)]

omit hf wed_100 in
private theorem disjoint_block_tail_bound {m : ℕ} {W : PositiveUnitWeights} (c : DisjointPrimeBlocks m) {δ : ℝ} (hδ : 0 ≤ δ) {T : Fin m → Finset ℕ}
    (hT : ∀ j, ∑ n ∈ W.s \ T j, W.w n ^ 2 ≤ δ ^ 2) {x : Fin m → configuration_space prime_measure_index} (hx : ∀ j, (x j).FiniteLeftContinuousFiltration (c.I j)) :
    ((exists_joint_modular_model W c).exists_ball_eventually_regular ((exists_joint_modular_model W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) x).norm ≤
      δ * √(∑ j, (x j).norm ^ 2) := by
  have com_108 : ((exists_joint_modular_model W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) =
      Finset.univ.sigma fun j => Finset.univ ×ˢ (W.s \ T j) := by
    ext a
    simp [exists_joint_modular_model]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(exists_joint_modular_model W c).norm_sq_eq_weighted_sum hx Finset.sdiff_subset, com_108, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum, Finset.sum_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  have pos : (0 : ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [exists_joint_modular_model, Finset.sum_product, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    div_pow, Real.sq_sqrt pos.le, ← Finset.sum_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n ^ 2) * (x j).norm ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hT j) (sq_nonneg _)

private theorem scaled_embedding_estimate {m : ℕ} {W : PositiveUnitWeights} (c : DisjointPrimeBlocks m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ j, ∃ T e, ScaledWeightEmbedding W (c.q j) (δ ^ 2) T e) {x : κ → Fin m → configuration_space prime_measure_index}
    (hx : ∀ i j, (x i j).FiniteLeftContinuousFiltration (c.I j)) :
    |f ⟨v, fun i => W.exists_ball_eventually_regular (c.pow (x i)), β⟩ - f ⟨v, fun i => W.exists_ball_eventually_regular (configuration_space.combine_configurations (List.ofFn (x i))), β⟩| ≤
      δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := by
  classical
  choose T e h using hW
  have mem : ∀ {a : Σ j, Fin (c.q j) × ℕ}, a ∈ (Finset.univ.sigma fun j => Finset.univ ×ˢ T j) → a.2.2 ∈ T a.1 :=
    fun ha => (Finset.mem_product.1 (Finset.mem_sigma.1 ha).2).2
  have bound := combine_witt_certificates P hf wed_100 β (exists_joint_modular_model W c) (finite_family_of_curried_bounds W c) (t := Finset.univ.sigma fun j => Finset.univ ×ˢ T j)
    (Finset.sigma_mono Finset.Subset.rfl fun j => Finset.product_subset_product_right (h j).sub)
    (e := fun a => (a.1, e a.1 a.2)) ?_ ?_ (fun _ _ => rfl) (fun a ha => (h a.1).weight _ _ (mem ha)) hx fun i => ?_
  · simp only [joint_model_step_eq W c (hx _), curried_family_step_eq W c (hx _)]
    refine bound.trans ?_
    rw [mul_left_comm, Finset.mul_sum Finset.univ _ δ]
    gcongr with i
    exact disjoint_block_tail_bound c hδ (fun j => (h j).com_108) (hx i)
  · rintro ⟨j, a⟩ ⟨j', a'⟩ eq
    obtain ⟨rfl, eq⟩ := Prod.mk.inj eq
    exact congrArg (Sigma.mk j) ((h j).inj eq)
  · exact Finset.image_subset_iff.2 fun a ha => Finset.mem_product.2 ⟨Finset.mem_univ _, (h a.1).mem _ _ (mem ha)⟩
  · rw [← joint_model_step_eq W c (hx i), ← curried_family_step_eq W c (hx i), W.norm_eventual_regular_eq (c.eventual_residue_models_of_filtrations (hx i)).1,
      W.norm_eventual_regular_eq (c.eventual_residue_models_of_filtrations (hx i)).2, c.norm_pow_eq_norm_combine (hx i)]
end analytic_measure_bound

private theorem theta_normalized_gap_basis (P : ConfigurationMeasureData) {f f' : prime_measure_space_type prime_measure_index} (hf : DominatedFunctional configuration_space.EventualResidueModel P.J f) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance prime_measure_index ρ κ),
      s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel → Tendsto (fun i => f (s.transform_theta_relations (exists_eventual_affine_exponent i).exists_ball_eventually_regular)) l (𝓝 (f' s))) : prime_measure_function_condition f' := by
  intro m c ρ κ _ _ _ v x β wed_100 hx
  have diff := ((lim ⟨v, fun i => c.pow (x i), β⟩ ⟨fun i => (c.eventual_residue_models_of_filtrations (hx i)).1, wed_100⟩).sub
    (lim ⟨v, fun i => configuration_space.combine_configurations (List.ofFn (x i)), β⟩ ⟨fun i => (c.eventual_residue_models_of_filtrations (hx i)).2, wed_100⟩)).abs
  have small : ∀ δ : ℝ, 0 < δ → _ ≤ δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := fun δ hδ =>
    le_of_tendsto diff <| ((eventually_all.2 fun j => eventually_exists_scaled_embedding (c.pos j) (pow_pos hδ 2)).filter_mono hl).mono
      fun _ h => scaled_embedding_estimate P hf wed_100 β c hδ.le h hx
  have h_loc_7249 : Tendsto (fun δ : ℝ => δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, id] using (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (a := (0 : ℝ)) _
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto h_loc_7249 (eventually_mem_nhdsWithin.mono small)))

theorem matrix_conditions_of_compatibility : ∃ W : ℕ → PositiveUnitWeights, PositiveUnitWeights.InvariantPairApproximation W ∧ ∀ (P : ConfigurationMeasureData) (𝒰 : Ultrafilter ℕ) J Δ,
    (𝒰 : Filter ℕ) ≤ atTop → P.prime_measure_sequence_condition W 𝒰 J Δ → prime_measure_function_condition J ∧ ∀ ℓ, ℓ.Prime → prime_measure_function_condition (Δ ℓ) :=
  ⟨exists_eventual_affine_exponent, invariant_pair_approximation, fun P _ _ _ h𝒰 lim => ⟨theta_normalized_gap_basis P P.model.combine_projector_height_bounds h𝒰 fun s hs => (lim s hs).1,
    fun ℓ hℓ => theta_normalized_gap_basis P (P.model.dominated_functional_of_prime hℓ) h𝒰 fun s hs => (lim s hs).2 ℓ hℓ⟩⟩

end Ari_102
