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
variable (P : ConfigurationMeasureData) {f : prime_measure_space_type prime_measure_index} (hf : DominatedFunctional configuration_space.EventualResidueModel P.J f) {ρ κ : Type} [Fintype ρ]
  [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} (wed_100 : integer_matrix_condition_4 v) (β : κ → ℝ)
include hf wed_100

private theorem norm_bound_add_perturbation {I I' : Finset prime_measure_index} (hd : Disjoint I I') {a b : κ → configuration_space prime_measure_index}
    (ha : ∀ i, (a i).FiniteLeftContinuousFiltration I) (hb : ∀ i, (b i).FiniteLeftContinuousFiltration I') :
    |f ⟨v, fun i => (a i).add (b i), β⟩ - f ⟨v, a, β⟩| ≤ ∑ i, (b i).norm := by
  have pa : ∀ i, (a i).EventualResidueModel := fun i => ⟨I, ha i⟩
  have pab : ∀ i, ((a i).add (b i)).EventualResidueModel := fun i => ⟨_, (ha i).add (hb i) hd⟩
  have key : ∀ i, dist (P.F (a i)) (P.F ((a i).add (b i))) = (b i).norm := fun i => by
    rw [P.add _ _ _ _ (ha i) (hb i) hd, MetricCone.dist_add_right_1,
      (P.rep.projection_coloring_eq eventual_residue_model_closure P.model ⟨I', hb i⟩).2]
  refine abs_sub_le_iff.2 ⟨(hf.functional_sub_le_of_replacement eventual_residue_model_closure P.model ⟨v, fun i => (a i).add (b i), β⟩ a
    ⟨pab, wed_100⟩ pa).trans (Finset.sum_le_sum fun i _ => ?_), (hf.functional_sub_le_of_replacement eventual_residue_model_closure P.model
    ⟨v, a, β⟩ (fun i => (a i).add (b i)) ⟨pa, wed_100⟩ pab).trans (Finset.sum_le_sum fun i _ => ?_)⟩
  · exact (P.rep.bound_of_finite_agreement eventual_residue_model_closure P.model (pab i) (pa i)).trans
      ((dist_comm _ _).trans (key i)).le
  · exact (P.rep.bound_of_finite_agreement eventual_residue_model_closure P.model (pa i) (pab i)).trans (key i).le
private theorem combine_witt_certificates {m : ℕ} {I : Fin m → Finset prime_measure_index} {A A' : Type} [DecidableEq A]
    [DecidableEq A'] (𝓕 : witt_homogeneous_certificate I A) (𝓖 : witt_homogeneous_certificate I A') {t : Finset A} (ht : t ⊆ 𝓕.s) {e : A → A'}
    (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a)
    {x : κ → Fin m → configuration_space prime_measure_index} (hx : ∀ i j, (x i j).FiniteLeftContinuousFiltration (I j))
    (total : ∀ i, (𝓕.exists_ball_eventually_regular 𝓕.s (x i)).norm = (𝓖.exists_ball_eventually_regular 𝓖.s (x i)).norm) :
    |f ⟨v, fun i => 𝓕.exists_ball_eventually_regular 𝓕.s (x i), β⟩ - f ⟨v, fun i => 𝓖.exists_ball_eventually_regular 𝓖.s (x i), β⟩| ≤
      2 * ∑ i, (𝓕.exists_ball_eventually_regular (𝓕.s \ t) (x i)).norm := by
  obtain ⟨g, exists_polynomial_lift_with_support, hg⟩ := 𝓕.exists_admissible_permutation 𝓖 ht inj mem hj hw
  have sF : 𝓕.s \ t ⊆ 𝓕.s := Finset.sdiff_subset
  have product_coordinate_model_of_automorphic_norm : 𝓖.s \ t.image e ⊆ 𝓖.s := Finset.sdiff_subset
  have pri_104 := norm_bound_add_perturbation P hf wed_100 β (𝓕.disjoint_bi_union_complement ht) (fun i => 𝓕.finite_filtration_bi_union (hx i) ht)
    fun i => 𝓕.finite_filtration_bi_union (hx i) sF
  have bounded_relation_complexity_comp := norm_bound_add_perturbation P hf wed_100 β (𝓖.disjoint_bi_union_complement mem) (fun i => 𝓖.finite_filtration_bi_union (hx i) mem)
    fun i => 𝓖.finite_filtration_bi_union (hx i) product_coordinate_model_of_automorphic_norm
  have mv : f ⟨v, fun i => 𝓖.exists_ball_eventually_regular (t.image e) (x i), β⟩ = f ⟨v, fun i => 𝓕.exists_ball_eventually_regular t (x i), β⟩ := by
    rw [← hf.exists_bihomogeneous_coordinates.move ⟨v, fun i => 𝓕.exists_ball_eventually_regular t (x i), β⟩ g ⟨fun i => ⟨_, 𝓕.finite_filtration_bi_union (hx i) ht⟩, wed_100⟩ exists_polynomial_lift_with_support]
    simp [DerivationEmbeddingInvariance.transform_theta_relations, hg _ (hx _)]
  have nR : ∀ i, (𝓖.exists_ball_eventually_regular (𝓖.s \ t.image e) (x i)).norm ≤ (𝓕.exists_ball_eventually_regular (𝓕.s \ t) (x i)).norm := fun i => by
    have a1 := configuration_space.norm_add_sq_of_disjoint (𝓕.finite_filtration_bi_union (hx i) ht) (𝓕.finite_filtration_bi_union (hx i) sF) (𝓕.disjoint_bi_union_complement ht)
    have a2 := configuration_space.norm_add_sq_of_disjoint (𝓖.finite_filtration_bi_union (hx i) mem) (𝓖.finite_filtration_bi_union (hx i) product_coordinate_model_of_automorphic_norm) (𝓖.disjoint_bi_union_complement mem)
    rw [← 𝓕.configuration_split_add ht, total i] at a1
    rw [← 𝓖.configuration_split_add mem, ← hg _ (hx i), configuration_space.EventualResidueModel.norm_move ⟨_, 𝓕.finite_filtration_bi_union (hx i) ht⟩ exists_polynomial_lift_with_support] at a2
    exact le_of_sq_le_sq (by linarith) (configuration_space.place_norm_nonneg _)
  have hS := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => nR i
  rw [funext fun i => 𝓕.configuration_split_add ht (x i), funext fun i => 𝓖.configuration_split_add mem (x i)]
  rw [abs_le] at pri_104 bounded_relation_complexity_comp ⊢
  constructor <;> linarith [pri_104.1, pri_104.2, bounded_relation_complexity_comp.1, bounded_relation_complexity_comp.2]
omit hf wed_100 in
private theorem disjoint_block_tail_bound {m : ℕ} {W : PositiveUnitWeights} (c : DisjointPrimeBlocks m) {δ : ℝ} (hδ : 0 ≤ δ)
    {T : Fin m → Finset ℕ} (hT : ∀ j, ∑ n ∈ W.s \ T j, W.w n ^ 2 ≤ δ ^ 2) {x : Fin m → configuration_space prime_measure_index}
    (hx : ∀ j, (x j).FiniteLeftContinuousFiltration (c.I j)) :
    ((exists_joint_modular_model W c).exists_ball_eventually_regular ((exists_joint_modular_model W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) x).norm ≤
      δ * √(∑ j, (x j).norm ^ 2) := by
  have e : (exists_joint_modular_model W c).s \ Finset.univ.sigma (fun j => Finset.univ ×ˢ T j) =
      Finset.univ.sigma fun j => Finset.univ ×ˢ (W.s \ T j) := by
    ext ⟨j, k, n⟩; simp [exists_joint_modular_model]
  rw [e]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(exists_joint_modular_model W c).norm_sq_eq_weighted_sum hx (e ▸ Finset.sdiff_subset), mul_pow, Real.sq_sqrt (by positivity),
    Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hq : (0 : ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [exists_joint_modular_model, Finset.sum_product, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n ^ 2) * (x j).norm ^ 2 := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_pow, div_pow, one_pow, Real.sq_sqrt hq.le]
        exact Finset.sum_congr rfl fun n _ => by field_simp
    _ ≤ δ ^ 2 * (x j).norm ^ 2 := by gcongr; exact hT j
private theorem scaled_embedding_estimate {m : ℕ} {W : PositiveUnitWeights} (c : DisjointPrimeBlocks m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ j, ∃ T e, ScaledWeightEmbedding W (c.q j) (δ ^ 2) T e) {x : κ → Fin m → configuration_space prime_measure_index}
    (hx : ∀ i j, (x i j).FiniteLeftContinuousFiltration (c.I j)) :
    |f ⟨v, fun i => W.exists_ball_eventually_regular (c.pow (x i)), β⟩ -
      f ⟨v, fun i => W.exists_ball_eventually_regular (configuration_space.combine_configurations (List.ofFn (x i))), β⟩| ≤
      δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := by
  choose T e hA using hW
  rw [funext fun i => joint_model_step_eq W c (hx i), funext fun i => curried_family_step_eq W c (hx i)]
  have inj : Function.Injective fun a : Σ j, Fin (c.q j) × ℕ => (a.1, e a.1 a.2) := by
    rintro ⟨j, k, n⟩ ⟨j', k', n'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hA j).inj h)
    rfl
  refine (combine_witt_certificates P hf wed_100 β (exists_joint_modular_model W c) (finite_family_of_curried_bounds W c)
    (t := Finset.univ.sigma fun j => Finset.univ ×ˢ T j)
    (fun ⟨j, k, n⟩ ha => by simpa [exists_joint_modular_model] using (hA j).sub (by simpa using ha)) inj
    (Finset.image_subset_iff.2 fun ⟨j, k, n⟩ ha => by
      simpa [finite_family_of_curried_bounds] using (hA j).mem k n (by simpa using ha))
    (fun _ _ => rfl) (fun ⟨j, k, n⟩ ha => (hA j).weight k n (by simpa using ha)) hx fun i => by
    simp only [← joint_model_step_eq W c (hx i), ← curried_family_step_eq W c (hx i), W.norm_eventual_regular_eq, c.eventual_residue_models_of_filtrations (hx i),
      c.norm_pow_eq_norm_combine (hx i)]).trans ?_
  rw [mul_left_comm δ 2, Finset.mul_sum _ _ δ]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    disjoint_block_tail_bound c hδ (fun j => (hA j).com_108) (hx i)) two_pos.le
end analytic_measure_bound

private theorem theta_normalized_gap_basis (P : ConfigurationMeasureData) {f f' : prime_measure_space_type prime_measure_index} (hf : DominatedFunctional configuration_space.EventualResidueModel P.J f)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance prime_measure_index ρ κ),
      s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel → Tendsto (fun i => f (s.transform_theta_relations (exists_eventual_affine_exponent i).exists_ball_eventually_regular)) l (𝓝 (f' s))) :
    prime_measure_function_condition f' := by
  intro m c ρ κ _ _ _ v x β wed_100 hx
  have lim' := ((lim ⟨v, fun i => c.pow (x i), β⟩ ⟨fun i => (c.eventual_residue_models_of_filtrations (hx i)).1, wed_100⟩).sub
    (lim ⟨v, fun i => configuration_space.combine_configurations (List.ofFn (x i)), β⟩ ⟨fun i => (c.eventual_residue_models_of_filtrations (hx i)).2, wed_100⟩)).abs
  have hC : 0 ≤ 2 * ∑ i, √(∑ j, (x i j).norm ^ 2) := by positivity
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  have hδ := div_pos hε (add_pos_of_nonneg_of_pos hC one_pos)
  refine (le_of_tendsto lim' (((Filter.eventually_all.2 fun j =>
    eventually_exists_scaled_embedding (c.pos j) (pow_pos hδ 2)).filter_mono hl).mono fun i hi =>
      scaled_embedding_estimate P hf wed_100 β c hδ.le hi hx)).trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith
theorem matrix_conditions_of_compatibility : ∃ W : ℕ → PositiveUnitWeights, PositiveUnitWeights.InvariantPairApproximation W ∧
    ∀ (P : ConfigurationMeasureData) (𝒰 : Ultrafilter ℕ) J Δ, (𝒰 : Filter ℕ) ≤ atTop → P.prime_measure_sequence_condition W 𝒰 J Δ →
      prime_measure_function_condition J ∧ ∀ ℓ, ℓ.Prime → prime_measure_function_condition (Δ ℓ) := by
  exact ⟨exists_eventual_affine_exponent, invariant_pair_approximation, fun P 𝒰 J Δ hl h =>
    ⟨theta_normalized_gap_basis P P.model.combine_projector_height_bounds hl fun s hs => (h s hs).1, fun ℓ hℓ =>
      theta_normalized_gap_basis P (P.model.dominated_functional_of_prime hℓ) hl fun s hs => (h s hs).2 ℓ hℓ⟩⟩
end Ari_102
