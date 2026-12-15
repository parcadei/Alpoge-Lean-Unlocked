module

public import P.FiniteValuationEstimate_M55688

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteFamilies
variable {B Z W V A Z' W' : Type} {X X' : V → Type}

theorem siegel_pow_ne_zero {T : Inv_100 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.exists_uniform_valuation_bound_of_is_algebraic n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro h
  exact prod_ne_zero_iff.2 (fun _ _ => hx) (congrFun₃ h (fun b _ => z b) (fun b _ => w b) fun v _ => x v)

theorem siegel_product_ne_zero {S : Inv_100 B Z W V X} {T : Inv_100 B Z' W' V X'} (hS : S ≠ 0) (hT : T ≠ 0) : S.exists_bounded_integer_kernel_generators T ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hS
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  obtain ⟨z', hz'⟩ := Function.ne_iff.1 hT
  obtain ⟨w', hw'⟩ := Function.ne_iff.1 hz'
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hw'
  exact fun h => mul_ne_zero hx hx'
    (congrFun₃ h (fun b => (z b, z' b)) (fun b => (w b, w' b)) fun v => (x v, x' v))

variable [Fintype B] [DecidableEq B] [Fintype Z]

theorem exists_binary_nonvanishing_specialization {T : Inv_100 B Z W V X} (h0 : T ≠ 0) :
    ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ T.differential_family_estimate u θ ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  refine ⟨fun b _ => w b, fun b z' => if z' = z b then 1 else 0, fun b z' => ?_, fun h => hw ?_⟩
  · by_cases e : z' = z b <;> simp [e]
  · funext x
    simpa [Inv_100.differential_family_estimate, Fintype.prod_boole, ← funext_iff] using congrFun h x

def filtration_estimate_of_indep (X : V → Type) (Z W A : Type) (n : ℕ) : ∀ p, (Fin n → transformed_pair_mem X (fun _ : A => Z × W) p) →
    transformed_pair_mem (fun v => Fin n → X v) (fun _ : A => (Fin n → Z) × (Fin n → W)) p
  | .inl _, x => x
  | .inr _, x => (fun i => (x i).1, fun i => (x i).2)

variable [Fintype W]

theorem siegel_node_weight_filtration (T : Inv_100 B Z W V X) (node : A → B) (n : ℕ) (x : ∀ p, Fin n → transformed_pair_mem X (fun _ : A => Z × W) p) :
    exists_uniform_valuation_bound_of_is_algebraic n (T.siegel_node_weight node) x = (T.exists_uniform_valuation_bound_of_is_algebraic n).siegel_node_weight node fun p => filtration_estimate_of_indep X Z W A n p (x p) := by
  classical
  simp only [exists_uniform_valuation_bound_of_is_algebraic, Inv_100.siegel_node_weight]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun w => ?_
  rw [Fintype.prod_ite_zero]
  congr 1
  refine propext ⟨fun h a => ?_, fun h i a => ?_⟩
  · exact Prod.ext (funext fun i => congrArg Prod.fst (h i a)) (funext fun i => congrArg Prod.snd (h i a))
  · exact Prod.ext (congrFun (congrArg Prod.fst (h a)) i) (congrFun (congrArg Prod.snd (h a)) i)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem node_weight_evaluation_bound (F : Flat) (T : Inv_100 B Z W V X) (node : A → B) (n : ℕ) (y : V ⊕ A → double_block_equiv) :
    n * F.val (is_term_eval_section (T.siegel_node_weight node) y) ≤ F.val (is_term_eval_section ((T.exists_uniform_valuation_bound_of_is_algebraic n).siegel_node_weight node) y) :=
  F.pow (T.siegel_node_weight node) y n ▸ F.exists_residue_specialization (BasedComparisonFamily.sub' (filtration_estimate_of_indep X Z W A n) (siegel_node_weight_filtration T node n)) y

section exists_thresholds_for_auxiliary_residue_bounds
variable {D : FiniteFamilyData B} {ε γ₀ : ℝ}

omit [Fintype B] [DecidableEq B] in
theorem valuation_test_finite (D : FiniteFamilyData B) (b : B) : (D.exists_finite_valuation_test b).Finite := (Set.toFinite _).image _

omit [Fintype B] [DecidableEq B] in
theorem block_position_set_finite (D : FiniteFamilyData B) (t : D.J → ℝ) (b : B) : (D.block_position_set t b).Finite :=
  ((Set.toFinite _).image _).union ((Set.toFinite _).image _)

omit [Fintype B] in
theorem left_fiber_nonempty (hD : D.Num_100 ε γ₀) (b : B) : (D.exists_finite_valuation_test b).Nonempty :=
  let ⟨a, ha⟩ := hD.exists_theta_mem_mul_with_smul_identity b
  ⟨_, a, ha, rfl⟩

omit [Fintype B] in
theorem block_position_set_nonempty (hD : D.Num_100 ε γ₀) (hγ : 0 < γ₀) (t : D.J → ℝ) (b : B) : (D.block_position_set t b).Nonempty := by
  obtain ⟨a, ha⟩ := hD.exists_theta_mem_mul_with_smul_identity b
  rcases hc : D.partial_map a with _ | i
  · exact ⟨_, .inl ⟨a, ⟨ha, hc⟩, rfl⟩⟩
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.gamma_le_weight i)).ne'
  refine ⟨_, .inr ⟨j, ?_, rfl⟩⟩
  exact (hD.node_eq_of_some _ _ (hD.lookup_eq_some j)).trans <| (mem_filter.1 hj).2 ▸ (hD.node_eq_of_some a i hc).symm.trans ha

omit [Fintype B] in
theorem block_position_set_subset_convex_hull (hD : D.Num_100 ε γ₀) {t : D.J → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) (b : B) :
    D.block_position_set t b ⊆ convexHull ℝ (D.exists_finite_valuation_test b) := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨j, rfl, rfl⟩)
  · exact subset_convexHull ℝ _ ⟨a, ha.1, rfl⟩
  · have hk : D.pos (D.kronecker_mul_vec_apply_1 j) ∈ D.exists_finite_valuation_test (D.indexed_value j) := ⟨_, rfl, rfl⟩
    exact (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ hk) (hD.coordinate_mem_1 j) (ht j)

omit [Fintype B] [DecidableEq B] in
theorem block_family_convex_hull {R : Set double_block_equiv} {K S : B → Set double_block_equiv} (hK : block_family_condition R K) (hfin : ∀ b, (S b).Finite)
    (eva_108 : ∀ b, (S b).Nonempty) (hS : ∀ b, S b ⊆ K b) :
    block_family_condition R (fun b => convexHull ℝ (S b)) ∧ ∀ b, convexHull ℝ (S b) ⊆ K b :=
  have hsub := fun b => convexHull_min (hS b) (hK b).2.2.1
  ⟨fun b => ⟨(eva_108 b).convexHull, (hfin b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
    (hsub b).trans (hK b).2.2.2⟩, hsub⟩

omit [Fintype B] [DecidableEq V] in
theorem half_support_integral_extend_le (hD : D.Num_100 ε γ₀) {y : V → double_block_equiv} (hR : ∀ b, D.exists_finite_valuation_test b ⊆ exists_bounded_integer_arrays y) :
    Flat.half_support_integral (D.extend_block_coordinates y) ≤ Flat.half_support_integral y := by
  refine half_support_integral_mono _ _ ?_
  rintro (v | a | j | j)
  · exact (block_index_1 y v).2
  · exact hR _ ⟨a, rfl, rfl⟩
  · exact hR _ ⟨D.kronecker_mul_vec_apply_1 j, rfl, rfl⟩
  · exact convexHull_min (hR _) (convex_convexHull ℝ _) (hD.coordinate_mem_1 j)

end exists_thresholds_for_auxiliary_residue_bounds

end Ari_102.FiniteConfigurations.FiniteFamilies
