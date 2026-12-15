module

public import P.Measure_Poly_M35400
public import P.ExistsJointModularModel_M21928
public import P.UniformTestBounds_M18542
import P.MapPreservesBilinearForm_M69934

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMatrixActions
open weighted_atlas_transform int_102 Fin_101
variable {K : Type} [Field K] {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ]

theorem exists_split_matrix_representation {W : Type} [AddCommGroup W] [Module K W] (T : Submodule K (μ → W))
    (hT : ∀ f : Module.End K W, ∀ x ∈ T, (fun i => f (x i)) ∈ T) :
    ∃ (r : ℕ) (t : Matrix μ (Fin r) K) (s : Matrix (Fin r) μ K), s * t = 1 ∧ T = Submodule.map (arithmeticAction_1 W t) ⊤ := by
  classical
  let B : Submodule K (μ → K) :=
    { carrier := {b | ∀ w : W, (fun i => b i • w) ∈ T}
      add_mem' := fun ha hb w => by simp only [Pi.add_apply, add_smul]; exact T.add_mem (ha w) (hb w)
      zero_mem' := fun w => by simp only [Pi.zero_apply, zero_smul]; exact T.zero_mem
      smul_mem' := fun c _ hb w => by simp only [Pi.smul_apply, smul_assoc]; exact T.smul_mem c (hb w) }
  obtain ⟨g, hg⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  let e := (Module.finBasis K B).equivFun
  let t := LinearMap.toMatrix' (B.subtype ∘ₗ e.symm.toLinearMap)
  let s := LinearMap.toMatrix' (e.toLinearMap ∘ₗ g)
  have left : ∀ b : B, g b = b := fun b => LinearMap.congr_fun hg b
  have fix : ∀ b ∈ B, (t * s).mulVec b = b := fun b hb => by
    simp [t, s, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, left ⟨b, hb⟩]
  refine ⟨_, t, s, ?_, le_antisymm (fun x hx => ?_) ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg _ (LinearMap.ext fun c => by simp [left])
  · refine ⟨arithmeticAction_1 W s x, trivial, funext fun i => ?_⟩
    rw [matrix_action_comp_1, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    have := congrFun (fix (fun i => φ (x i)) fun w => hT (φ.smulRight w) x hx) i
    simpa [binary_map_apply_eq_sum, sub_eq_zero, Matrix.mulVec, dotProduct] using this
  · rintro _ ⟨y, -, rfl⟩
    rw [show arithmeticAction_1 W t y = ∑ ρ, fun i => t i ρ • y ρ from funext fun i => by simp [binary_map_apply_eq_sum, Finset.sum_apply]]
    exact T.sum_mem fun ρ _ => (e.symm (Pi.single ρ 1)).2 (y ρ)

theorem mem_product_iff_columns_rows {M : int_102.{0} K} {S : M.Sub ι} {T : M.Sub μ} {x : ι × μ → M.W} :
    x ∈ (S.sum_bilinear_columns_mul_transpose T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr Sub.mem_weighted_product_iff (Sub.mem_matrix_preimage_iff.trans ?_)
  rw [matrix_action_eq_reindex Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact Sub.mem_weighted_product_iff

variable {M : Fin_101.{0} K} {ρ : Type} [Fintype ρ]

open Classical in
def block_diagonal_lift (ι : Type) (t : Matrix (μ × κ) ρ K) : Matrix ((ι × μ) × κ) (ι × ρ) K :=
  fun p q => if q.1 = p.1.1 then t (p.1.2, p.2) q.2 else 0

omit [Fintype μ] [Fintype κ] in
theorem arithmetic_action_block_diagonal_lift (t : Matrix (μ × κ) ρ K) (z : ι × ρ → M.W) (i : ι) :
    (fun q : μ × κ => arithmeticAction_1 M.W (block_diagonal_lift ι t) z ((i, q.1), q.2)) = arithmeticAction_1 M.W t fun j => z (i, j) := by
  classical
  funext q
  simp [binary_map_apply_eq_sum, block_diagonal_lift, Fintype.sum_prod_type, Finset.sum_ite_irrel]

omit [Fintype ι] in
theorem matrix_action_mem_of_maps_le {A : M.Sub ι} (c : ρ → K) {z : ι → ρ → M.W} (hz : ∀ j, (fun i => z i j) ∈ A.1) :
    (fun i => ∑ j, c j • z i j) ∈ A.1 := by
  rw [show (fun i => ∑ j, c j • z i j) = ∑ j, c j • fun i => z i j from funext fun i => by simp [Finset.sum_apply]]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (hz j)

variable [DecidableEq ρ] {t : Matrix (μ × κ) ρ K} {s : Matrix ρ (μ × κ) K}

theorem tensor_eq_map_product (h : s * t = 1) (A : M.Sub ι) {T : (M.toint_102.exists_joint_modular_model κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    flat ((lift_subspace κ A).sum_bilinear_columns_mul_transpose T) = (Sub.wei_100 fun _ : ρ => A).map (block_diagonal_lift ι t) := by
  have row : ∀ y : μ → κ → M.W, y ∈ T.1 ↔ ∃ z, arithmeticAction_1 M.W t z = fun q => y q.1 q.2 := fun y => by
    rw [← flat.symm_apply_apply T, mem_flat_symm_iff, hT]
    exact ⟨fun ⟨z, _, e⟩ => ⟨z, e⟩, fun ⟨z, e⟩ => ⟨z, trivial, e⟩⟩
  refine Sub.ext fun x => mem_right_pullback_iff.trans (mem_product_iff_columns_rows.trans ⟨fun ⟨col, exists_complementary_rank_minor⟩ => ?_, ?_⟩)
  · refine ⟨fun q => arithmeticAction_1 M.W s (fun m => x ((q.1, m.1), m.2)) q.2, Sub.mem_weighted_product_iff.2 fun j => ?_, funext fun q => ?_⟩
    · exact matrix_action_mem_of_maps_le (s j) fun m => mem_lift_subspace_iff.1 (col m.1) m.2
    · obtain ⟨z, hz⟩ := (row _).1 (exists_complementary_rank_minor q.1.1)
      refine (congrFun (arithmetic_action_block_diagonal_lift t _ q.1.1) (q.1.2, q.2)).trans ?_
      change arithmeticAction_1 M.W t (arithmeticAction_1 M.W s fun m => x ((q.1.1, m.1), m.2)) _ = _
      rw [← hz, matrix_action_comp_1 s, h, one_matrix_action, hz]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun m => mem_lift_subspace_iff.2 fun k => ?_, fun i => (row _).2 ⟨_, (arithmetic_action_block_diagonal_lift t z i).symm⟩⟩
    rw [show (fun i => arithmeticAction_1 M.W (block_diagonal_lift ι t) z ((i, m), k)) = fun i => ∑ j, t (m, k) j • z (i, j) from
      funext fun i => congrFun (arithmetic_action_block_diagonal_lift t z i) (m, k)]
    exact matrix_action_mem_of_maps_le _ (Sub.mem_weighted_product_iff.1 hz)

theorem eventually_bounded_ratio_1 (ρ : Type) [Fintype ρ] (A : M.Sub ι) :
    eta_100 (M := M) (Sub.wei_100 fun _ : ρ => A) = Fintype.card ρ * eta_100 A := by
  simp [product_dimension_eq_sum]

theorem measure_map_of_injective (t : Matrix μ ι K) (h : ∀ x, arithmeticAction_1 M.W t x = 0 → x = 0) (A : M.Sub ι) :
    eta_100 (M := M) (A.map t) = eta_100 A := by
  have ker : A ⊓ Sub.exi_108 t ⊥ = ⊥ := bot_unique fun x hx => h x hx.2
  rw [weight_eq_map_add_inf_ker t A, ker, bottom_weight_eq_zero, add_zero]

theorem multiplier_of_split_image (h : s * t = 1) (A : M.Sub ι) {T : (M.toint_102.exists_joint_modular_model κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    eta_100 (M := M) (flat ((lift_subspace κ A).sum_bilinear_columns_mul_transpose T)) = Fintype.card ρ * eta_100 A := by
  rw [tensor_eq_map_product h A hT, measure_map_of_injective, eventually_bounded_ratio_1]
  refine fun z hz => funext fun q => ?_
  have e : arithmeticAction_1 M.W t (fun j => z (q.1, j)) = 0 := by rw [← arithmetic_action_block_diagonal_lift, hz]; rfl
  have := congrArg (arithmeticAction_1 M.W s) e
  rw [matrix_action_comp_1, h, one_matrix_action, map_zero] at this
  exact congrFun this q.2

theorem multiplier_of_left_inverse (h : s * t = 1) : eta_100 (M := M) (Sub.map t ⊤) = Fintype.card ρ * M.paired_integrals_eq_diagonal := by
  rw [measure_map_of_injective, rank_top_eq_card]
  intro x hx
  rw [← one_matrix_action (R := K) x, ← h, matrix_mul_action_eq_comp_apply, hx, map_zero]

def energy_gap_le_perturbed_norm_sq (M : Fin_101.{0} K) : Fin_101.{0} K := (M.exists_joint_modular_model (Fin 2)).small_range_specialization (1 / 2) (by norm_num)

theorem joint_model_multiplier_bound (A : (M.toint_102.exists_joint_modular_model (Fin 2)).Sub ι) : eta_100 (M := energy_gap_le_perturbed_norm_sq M) A = eta_100 (M := M) (flat A) / 2 := by
  refine (bounded_ratio_of_smul (M.exists_joint_modular_model (Fin 2)) _ _ A).trans ?_
  rw [multiplier_of_joint_subobject]
  push_cast
  ring

def weighted_linear_operator (M : Fin_101.{0} K) : M.toint_102.Hom (energy_gap_le_perturbed_norm_sq M).toint_102 := joint_model_hom M.toint_102 (Fin 2)

theorem eventually_bounded_ratio_subspace (A : M.Sub ι) : eta_100 (M := energy_gap_le_perturbed_norm_sq M) ((weighted_linear_operator M).app ι A) = eta_100 A := by
  refine (joint_model_multiplier_bound (lift_subspace (Fin 2) A)).trans ?_
  rw [flat_lift_subspace_eq_product, eventually_bounded_ratio_1]
  simp

theorem weighted_operator_range_independent (hM : M.paired_integrals_eq_diagonal = 1) {𝒰 : Set ((energy_gap_le_perturbed_norm_sq M).Sub Unit)}
    (h : ∀ f : Module.End K M.W, ∀ U ∈ 𝒰, U.UniformTestBounds (f.compLeft (Fin 2))) :
    Indep (Set.range ((weighted_linear_operator M).app Unit)) 𝒰 := by
  intro ι μ _ _ S T hS hT
  obtain ⟨A, -, rfl⟩ := exists_generated_sublattice_preimage (𝒱 := Set.univ) (weighted_linear_operator M) (fun U hU => hU.imp fun _ e => ⟨trivial, e⟩) hS
  obtain ⟨r, t, s, hst, e⟩ := exists_split_matrix_representation (flat (M := M.toint_102) (κ := Fin 2) T).1
    fun f x hx => hT.der_100 (h f) _ hx
  have e' : flat (M := M.toint_102) (κ := Fin 2) T = Sub.map t ⊤ := Subtype.ext e
  rw [eventually_bounded_ratio_subspace, joint_model_multiplier_bound T, e', multiplier_of_left_inverse hst, hM]
  refine (joint_model_multiplier_bound ((lift_subspace (Fin 2) A).sum_bilinear_columns_mul_transpose T)).trans ?_
  rw [multiplier_of_split_image hst A e']
  ring
end Ari_102.PrimeLocalAnalysis.ModularMatrixActions
