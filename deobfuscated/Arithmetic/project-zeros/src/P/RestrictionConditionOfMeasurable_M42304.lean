module
public import P.PairingResidueWeights_M05742
public import P.WittMatrixEstimate_M91437
public import P.DenMulMatrixEqOne_M29024

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ArithmeticMatrixMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n r : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

def sign_order_data_of_list {ι : Type} (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) : SignOrderData r :=
  (l.map fun k => eq_zero_of_forall_lie_eq_zero (c k) (U k)).sum

private theorem zero_family_bound : com_125.nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) := by
  refine ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem nonnegative_family_bound_add_1 {a b : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (hb : com_125.nonnegative_function_family_bound n b) :
    com_125.nonnegative_function_family_bound n (a + b) := by
  obtain ⟨ham, ⟨A, hA⟩, h_arg_5693, h_loc_21498⟩ := ha
  obtain ⟨dedekind_bound_of_eliminant, ⟨B, hB⟩, h_arg_14130, hbz⟩ := hb
  refine ⟨fun m => (ham m).add (dedekind_bound_of_eliminant m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (h_arg_5693 m μ) (h_arg_14130 m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, h_loc_21498 m hm, hbz m hm, add_zero]

private theorem local_mean_add (f g : ℝ → ℝ≥0) : com_125.mat_100 p (f + g) = com_125.mat_100 p f + com_125.mat_100 p g :=
  Set.indicator_add' _ _ _

private theorem prime_profile_pairing_add_left {γ γ' δ : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') (hδ : measurable_bounded_on_fundamental_interval p δ) :
    pri_101 p (γ + γ') δ = pri_101 p γ δ + pri_101 p γ' δ := by
  unfold pri_101
  rw [← integral_add (com_125.Cone.den_mul_matrix_eq_one h hδ) (com_125.Cone.den_mul_matrix_eq_one h' hδ)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

private theorem prime_profile_pairing_add {γ γ' δ : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') (hδ : measurable_bounded_on_fundamental_interval p δ) :
    pri_101 p δ (γ + γ') = pri_101 p δ γ + pri_101 p δ γ' := by
  unfold pri_101
  rw [← integral_add (com_125.Cone.den_mul_matrix_eq_one hδ h) (com_125.Cone.den_mul_matrix_eq_one hδ h')]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

private theorem prime_profile_value_add {γ γ' : ℝ → ℝ≥0} (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') :
    prime_profile_value p (γ + γ') = prime_profile_value p γ + prime_profile_value p γ' := by
  unfold prime_profile_value
  rw [← integral_add (com_125.Cone.section_lifting_of_interpolation h) (com_125.Cone.section_lifting_of_interpolation h')]
  congr 1

private theorem sign_order_data_cons {ι : Type} (k : ι) (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) :
    sign_order_data_of_list (k :: l) c U = eq_zero_of_forall_lie_eq_zero (c k) (U k) + sign_order_data_of_list l c U := by
  simp [sign_order_data_of_list]

theorem restriction_condition_of_measurable {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : coefficient_level_condition n c) {U : Set ℝ} (hU : MeasurableSet U)
    (hUI : U ⊆ ima_100 p) : sign_order_condition_1 n (eq_zero_of_forall_lie_eq_zero c U) := by
  intro i
  have hg : Measurable (Ari_102.Pri_101.recursive_weight_bound U) := measurable_real_toNNReal.indicator hU
  have hgb : ∀ μ, Ari_102.Pri_101.recursive_weight_bound U μ ≤ (p : ℝ).toNNReal := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp only [Ari_102.Pri_101.recursive_weight_bound, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hUI hμ).2.le
    · simp [Ari_102.Pri_101.recursive_weight_bound, Set.indicator_of_notMem hμ]
  refine ⟨fun m => hg.const_smul (c i m), ⟨c i 0 * (p : ℝ).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · show c i m * Ari_102.Pri_101.recursive_weight_bound U μ ≤ _
    exact mul_le_mul' (hc.1 i (Nat.zero_le m)) (hgb μ)
  · show c i (m + 1) * Ari_102.Pri_101.recursive_weight_bound U μ ≤ c i m * Ari_102.Pri_101.recursive_weight_bound U μ
    exact mul_le_mul_of_nonneg_right (hc.1 i (Nat.le_succ m)) (by positivity)
  · show c i m • Ari_102.Pri_101.recursive_weight_bound U = 0
    rw [hc.2 i m hm, _root_.zero_smul]

theorem sign_order_data_of_list_spec {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, coefficient_level_condition n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ ima_100 p) :
    sign_order_condition_1 n (sign_order_data_of_list l c U) := by
  induction l with
  | nil =>
    intro i
    have e : sign_order_data_of_list ([] : List ι) c U = 0 := by simp [sign_order_data_of_list]
    rw [e]
    exact zero_family_bound
  | cons k l ih =>
    rw [sign_order_data_cons]
    intro i
    exact nonnegative_family_bound_add_1 (restriction_condition_of_measurable (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)) i)
      (ih (fun k' hk' => hc k' (by simp [hk'])) (fun k' hk' => hU k' (by simp [hk']))
        (fun k' hk' => hUI k' (by simp [hk'])) i)

private theorem sign_order_zero : sign_order_condition_1 n (0 : SignOrderData r) := fun _ => zero_family_bound

private theorem sign_order_sum_bound {ι : Type} (F : SignOrderData r → ℝ) (h0 : F 0 = 0)
    (log_height_add_le_of_finrank_le : ∀ b b' : SignOrderData r, sign_order_condition_1 n b → sign_order_condition_1 n b' → F (b + b') = F b + F b') (l : List ι)
    {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, coefficient_level_condition n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ ima_100 p) :
    F (sign_order_data_of_list l c U) = (l.map fun k => F (eq_zero_of_forall_lie_eq_zero (c k) (U k))).sum := by
  induction l with
  | nil => simp [sign_order_data_of_list, h0]
  | cons k l ih =>
    have hc' : ∀ k' ∈ l, coefficient_level_condition n (c k') := fun k' hk' => hc k' (by simp [hk'])
    have hU' : ∀ k' ∈ l, MeasurableSet (U k') := fun k' hk' => hU k' (by simp [hk'])
    have h_mem_903 : ∀ k' ∈ l, U k' ⊆ ima_100 p := fun k' hk' => hUI k' (by simp [hk'])
    rw [sign_order_data_cons, log_height_add_le_of_finrank_le _ _ (restriction_condition_of_measurable (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)))
      (sign_order_data_of_list_spec l hc' hU' h_mem_903), ih hc' hU' h_mem_903]
    simp

private theorem sign_distance_add_right {a b b' : SignOrderData r} (ha : sign_order_condition_1 n a) (hb : sign_order_condition_1 n b) (hb' : sign_order_condition_1 n b') :
    sign_order_distance p n a (b + b') = sign_order_distance p n a b + sign_order_distance p n a b' := by
  unfold sign_order_distance com_125.Cone.sum_100
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, local_mean_add]
  exact prime_profile_pairing_add (com_125.Cone.residue_comparison_of_bound (hb i) j).1 (com_125.Cone.residue_comparison_of_bound (hb' i) j).1
    (com_125.Cone.residue_comparison_of_bound (ha i) j).1

private theorem sign_distance_add_left {a b b' : SignOrderData r} (ha : sign_order_condition_1 n a) (hb : sign_order_condition_1 n b) (hb' : sign_order_condition_1 n b') :
    sign_order_distance p n (b + b') a = sign_order_distance p n b a + sign_order_distance p n b' a := by
  unfold sign_order_distance com_125.Cone.sum_100
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, local_mean_add]
  exact prime_profile_pairing_add_left (com_125.Cone.residue_comparison_of_bound (hb i) j).1 (com_125.Cone.residue_comparison_of_bound (hb' i) j).1
    (com_125.Cone.residue_comparison_of_bound (ha i) j).1

private theorem sign_weight_add {b b' : SignOrderData r} (hb : sign_order_condition_1 n b) (hb' : sign_order_condition_1 n b') :
    sign_weight p n (b + b') = sign_weight p n b + sign_weight p n b' := by
  unfold sign_weight com_125.Cone.paired_integrals_eq_diagonal
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, local_mean_add]
  exact prime_profile_value_add (com_125.Cone.residue_comparison_of_bound (hb i) j).1 (com_125.Cone.residue_comparison_of_bound (hb' i) j).1

private theorem fundamental_interval_identity_profile : measurable_bounded_on_fundamental_interval p (com_125.mat_100 p fun μ : ℝ => μ.toNNReal) := by
  refine ⟨measurable_real_toNNReal.indicator com_125.Cone.mea_101, ⟨(p : ℝ).toNNReal, ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (Real.toNNReal_le_toNNReal hμ.2.le)

private theorem sign_order_measure_add {b b' : SignOrderData r} (hb : sign_order_condition_1 n b) (hb' : sign_order_condition_1 n b') :
    sign_order_measure p n (b + b') = sign_order_measure p n b + sign_order_measure p n b' := by
  have key : ∀ i, ∑ j ∈ Finset.range n, pri_101 p (com_125.mat_100 p ((b + b') i j)) (com_125.mat_100 p fun μ => μ.toNNReal) =
      ∑ j ∈ Finset.range n, pri_101 p (com_125.mat_100 p (b i j)) (com_125.mat_100 p fun μ => μ.toNNReal) +
      ∑ j ∈ Finset.range n, pri_101 p (com_125.mat_100 p (b' i j)) (com_125.mat_100 p fun μ => μ.toNNReal) := by
    intro i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (b + b') i j = b i j + b' i j from rfl, local_mean_add]
    exact prime_profile_pairing_add_left (com_125.Cone.residue_comparison_of_bound (hb i) j).1 (com_125.Cone.residue_comparison_of_bound (hb' i) j).1 fundamental_interval_identity_profile
  simp only [sign_order_measure, key, mul_add, Finset.sum_add_distrib]

theorem optional_residue_weight_formula (int_109 : siegel_uniformization_1 Z) {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, coefficient_level_condition n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ ima_100 p)
    (v : marked_geometric_fiber) :
    optional_residue_weight S n (sign_order_data_of_list l c U) Z v = (l.map fun k => optional_residue_weight S n (eq_zero_of_forall_lie_eq_zero (c k) (U k)) Z v).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    have h0 := optional_residue_weight_smul S (sign_order_zero (n := n) (r := r)) 0 int_109 v
    rw [_root_.smul_zero, MetricCone.nnreal_zero_smul] at h0
    have e : sign_order_data_of_list ([] : List ι) c U = 0 := by simp [sign_order_data_of_list]
    rw [e, h0]
    simp
  | cons k l ih =>
    have hc' : ∀ k' ∈ l, coefficient_level_condition n (c k') := fun k' hk' => hc k' (by simp [hk'])
    have hU' : ∀ k' ∈ l, MeasurableSet (U k') := fun k' hk' => hU k' (by simp [hk'])
    have h_mem_903 : ∀ k' ∈ l, U k' ⊆ ima_100 p := fun k' hk' => hUI k' (by simp [hk'])
    rw [sign_order_data_cons, optional_residue_weight_add_1 S (restriction_condition_of_measurable (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)))
      (sign_order_data_of_list_spec l hc' hU' h_mem_903) int_109 v, ih hc' hU' h_mem_903]
    simp

theorem residue_distance_zero {U U' : Set ℝ} (h : Disjoint U U') (c d : Fin (r + 1) → ℕ → ℝ≥0) :
    sign_order_distance p n (eq_zero_of_forall_lie_eq_zero c U) (eq_zero_of_forall_lie_eq_zero d U') = 0 := by
  unfold sign_order_distance com_125.Cone.sum_100
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hz : ∀ (e : ℝ≥0) (V : Set ℝ) (μ : ℝ), μ ∉ V → com_125.mat_100 p (e • Ari_102.Pri_101.recursive_weight_bound V) μ = 0 := by
    intro e V μ hV
    simp [com_125.mat_100, Set.indicator_apply, Ari_102.Pri_101.recursive_weight_bound, hV]
  unfold pri_101
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [eq_zero_of_forall_lie_eq_zero, Pi.zero_apply]
  by_cases hμ : μ ∈ U
  · rw [hz _ _ μ (Set.disjoint_left.1 h hμ)]
    simp
  · rw [hz _ _ μ hμ]
    simp

theorem sign_order_distance_bound_1 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, coefficient_level_condition n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ ima_100 p)
    {a : SignOrderData r} (ha : sign_order_condition_1 n a) :
    sign_order_distance p n a (sign_order_data_of_list l c U) = (l.map fun k => sign_order_distance p n a (eq_zero_of_forall_lie_eq_zero (c k) (U k))).sum := by
  exact sign_order_sum_bound (fun b => sign_order_distance p n a b)
    (by simp [sign_order_distance, com_125.Cone.sum_100, pri_101, com_125.mat_100])
    (fun b b' hb hb' => sign_distance_add_right ha hb hb') l hc hU hUI

theorem sign_order_distance_bound {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, coefficient_level_condition n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ ima_100 p)
    {a : SignOrderData r} (ha : sign_order_condition_1 n a) :
    sign_order_distance p n (sign_order_data_of_list l c U) a = (l.map fun k => sign_order_distance p n (eq_zero_of_forall_lie_eq_zero (c k) (U k)) a).sum := by
  exact sign_order_sum_bound (fun b => sign_order_distance p n b a)
    (by simp [sign_order_distance, com_125.Cone.sum_100, pri_101, com_125.mat_100])
    (fun b b' hb hb' => sign_distance_add_left ha hb hb') l hc hU hUI

theorem sign_order_list_comp_rev {ι : Type} (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) :
    sign_order_data_of_list l c U ∘ Fin.rev = sign_order_data_of_list l (fun k => c k ∘ Fin.rev) U := by
  induction l with
  | nil =>
    funext i
    simp [sign_order_data_of_list]
  | cons k l ih =>
    rw [sign_order_data_cons, sign_order_data_cons, ← ih]
    rfl

theorem sign_weight_list_eq_sum {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, coefficient_level_condition n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ ima_100 p) :
    sign_weight p n (sign_order_data_of_list l c U) = (l.map fun k => sign_weight p n (eq_zero_of_forall_lie_eq_zero (c k) (U k))).sum := by
  exact sign_order_sum_bound (fun b => sign_weight p n b) (by simp [sign_weight, com_125.Cone.paired_integrals_eq_diagonal, prime_profile_value, com_125.mat_100])
    (fun b b' hb hb' => sign_weight_add hb hb') l hc hU hUI

theorem sign_measure_list_eq_sum {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, coefficient_level_condition n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ ima_100 p) :
    sign_order_measure p n (sign_order_data_of_list l c U) = (l.map fun k => sign_order_measure p n (eq_zero_of_forall_lie_eq_zero (c k) (U k))).sum := by
  exact sign_order_sum_bound (fun b => sign_order_measure p n b) (by simp [sign_order_measure, pri_101, com_125.mat_100])
    (fun b b' hb hb' => sign_order_measure_add hb hb') l hc hU hUI

theorem projective_coefficient_restriction_bound {a : SignOrderData r} (ha : prime_sign_condition p a) {μ : ℝ} (hμ : μ ∈ ima_100 p) (U : Set ℝ) :
    prime_sign_condition p (eq_zero_of_forall_lie_eq_zero (projective_coefficient a μ) U) := by
  refine ⟨fun i j ν _ => ?_, fun i j ν _ => ?_⟩
  · have h := ha.1 i j μ hμ
    show a i.succ j μ / μ.toNNReal * Ari_102.Pri_101.recursive_weight_bound U ν ≤ a i.castSucc j μ / μ.toNNReal * Ari_102.Pri_101.recursive_weight_bound U ν
    gcongr
  · have h := ha.2 i j μ hμ
    show a i.castSucc (j + 1) μ / μ.toNNReal * Ari_102.Pri_101.recursive_weight_bound U ν ≤ a i.succ j μ / μ.toNNReal * Ari_102.Pri_101.recursive_weight_bound U ν
    gcongr

theorem projective_coefficient_condition {a : SignOrderData r} (ha : denominator_growth_condition p a) {μ : ℝ} (hμ : μ ∈ ima_100 p) (U : Set ℝ) :
    denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero (projective_coefficient a μ) U) := by
  intro i j ν _
  have h := ha i j μ hμ
  show a i.succ j μ / μ.toNNReal * Ari_102.Pri_101.recursive_weight_bound U ν ≤ a i.castSucc j μ / μ.toNNReal * Ari_102.Pri_101.recursive_weight_bound U ν
  gcongr

theorem projective_restriction_successor_bound {a : SignOrderData r} {μ : ℝ} (hμ : μ ∈ ima_100 p)
    (h : ∀ (i : Fin r) (l : ℕ), a i.castSucc l μ ≤ a i.succ l μ + μ.toNNReal) (U : Set ℝ) :
    sign_order_weight_condition p (recursive_weight_bound U) (eq_zero_of_forall_lie_eq_zero (projective_coefficient a μ) U) := by
  intro i j ν _
  have hμ' : 0 < μ.toNNReal := Real.toNNReal_pos.2 (by linarith [hμ.1])
  have h1 : a i.castSucc j μ / μ.toNNReal ≤ a i.succ j μ / μ.toNNReal + 1 := by
    rw [div_le_iff₀ hμ', add_mul, div_mul_cancel₀ _ hμ'.ne', one_mul]
    exact h i j
  show a i.castSucc j μ / μ.toNNReal * Ari_102.Pri_101.recursive_weight_bound U ν ≤
    a i.succ j μ / μ.toNNReal * Ari_102.Pri_101.recursive_weight_bound U ν + Ari_102.Pri_101.recursive_weight_bound U ν
  calc a i.castSucc j μ / μ.toNNReal * Ari_102.Pri_101.recursive_weight_bound U ν
      ≤ (a i.succ j μ / μ.toNNReal + 1) * Ari_102.Pri_101.recursive_weight_bound U ν := by gcongr
    _ = _ := by rw [add_mul, one_mul]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ArithmeticMatrixMeasure
