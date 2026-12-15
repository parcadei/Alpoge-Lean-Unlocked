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
  let L : W → (μ → K) →ₗ[K] (μ → W) := fun w => LinearMap.pi fun i => (LinearMap.proj i).smulRight w
  let B := ⨅ w, T.comap (L w)
  let b := Module.finBasis K B
  let t : Matrix μ (Fin (Module.finrank K B)) K := Matrix.of fun i j => (b j : μ → K) i
  have inj : LinearMap.ker (Matrix.toLin' t) = ⊥ := by
    refine LinearMap.ker_eq_bot.2 fun v v' e => b.equivFun.symm.injective (Subtype.ext (funext fun i => ?_))
    simpa [Matrix.mulVec, dotProduct, mul_comm, t] using congrFun e i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  refine ⟨_, t, LinearMap.toMatrix' g, by
    rw [← LinearMap.toMatrix'_toLin' t, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id], ?_⟩
  have hU : ∀ c ∈ B, ∀ w : W, (fun i => c i • w) ∈ Submodule.map (arithmeticAction_1 W t) ⊤ := fun c hc w => by
    refine ⟨fun j => b.repr ⟨c, hc⟩ j • w, trivial, funext fun i => ?_⟩
    have h := congrFun (congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)) i
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp [binary_map_apply_eq_sum, ← h, Finset.sum_smul, smul_smul, t, mul_comm]
  refine le_antisymm (fun x hx => ?_) ?_
  · let E := Submodule.span K (Set.range x)
    have : Module.Finite K E := FiniteDimensional.span_of_finite K (Set.finite_range x)
    let e := Module.finBasis K E
    choose φ hφ using fun k => LinearMap.exists_extend (e.coord k)
    have hx' : x = ∑ k, fun i => φ k (x i) • (e k : W) := funext fun i => by
      have h := congrArg Subtype.val (e.sum_repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      conv_lhs => rw [← h]
      simp [Finset.sum_apply, ← e.coord_apply, ← LinearMap.congr_fun (hφ _)]
    exact hx' ▸ Submodule.sum_mem _ fun k _ => hU _ ((Submodule.mem_iInf _).2 fun w => hT ((φ k).smulRight w) x hx) _
  · rintro _ ⟨y, -, rfl⟩
    convert T.sum_mem (t := Finset.univ) fun j _ => (Submodule.mem_iInf _).1 (b j).2 (y j)
    funext i
    simp [binary_map_apply_eq_sum, t, L, Finset.sum_apply]

theorem mem_product_iff_columns_rows {M : int_102.{0} K} {S : M.Sub ι} {T : M.Sub μ} {x : ι × μ → M.W} :
    x ∈ (S.sum_bilinear_columns_mul_transpose T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  show x ∈ (Sub.wei_100 fun _ => S).1 ∧ x ∈ (Sub.exi_108 _ (Sub.wei_100 fun _ => T)).1 ↔ _
  refine and_congr Sub.mem_weighted_product_iff (Sub.mem_matrix_preimage_iff.trans (Sub.mem_weighted_product_iff.trans (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_)))))
  change ∑ q : ι × μ, _ = _
  rw [Finset.sum_eq_single (i, k) (fun q _ h => by simp [Prod.ext_iff] at h ⊢; tauto) (by simp)]
  simp

variable {M : Fin_101.{0} K} {ρ : Type} [Fintype ρ]

open Classical in
def block_diagonal_lift (ι : Type) (t : Matrix (μ × κ) ρ K) : Matrix ((ι × μ) × κ) (ι × ρ) K :=
  fun p q => if q.1 = p.1.1 then t (p.1.2, p.2) q.2 else 0

omit [Fintype μ] [Fintype κ] in
theorem arithmetic_action_block_diagonal_lift (t : Matrix (μ × κ) ρ K) (z : ι × ρ → M.W) (i : ι) :
    (fun q : μ × κ => arithmeticAction_1 M.W (block_diagonal_lift ι t) z ((i, q.1), q.2)) = arithmeticAction_1 M.W t fun j => z (i, j) := by
  funext q
  simp only [binary_map_apply_eq_sum, block_diagonal_lift, Fintype.sum_prod_type, ite_smul, zero_smul]
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp)]
  simp

omit [Fintype ι] in
theorem matrix_action_mem_of_maps_le {A : M.Sub ι} (c : ρ → K) {z : ι → ρ → M.W} (hz : ∀ j, (fun i => z i j) ∈ A.1) :
    (fun i => ∑ j, c j • z i j) ∈ A.1 := by
  convert A.1.sum_mem (t := Finset.univ) fun j _ => A.1.smul_mem (c j) (hz j)
  simp [Finset.sum_apply]

variable [DecidableEq ρ] {t : Matrix (μ × κ) ρ K} {s : Matrix ρ (μ × κ) K}

private theorem eq_zero_of_left_inverse_action {W : Type} [AddCommGroup W] [Module K W] {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq β] {a : Matrix α β K} {c : Matrix β α K} (h : c * a = 1) (x : β → W) (hx : arithmeticAction_1 W a x = 0) :
    x = 0 := by
  rw [← one_matrix_action (R := K) x, ← h, ← matrix_action_comp_1, hx, map_zero]

theorem tensor_eq_map_product (h : s * t = 1) (A : M.Sub ι) {T : (M.toint_102.exists_joint_modular_model κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    flat ((lift_subspace κ A).sum_bilinear_columns_mul_transpose T) = (Sub.wei_100 fun _ : ρ => A).map (block_diagonal_lift ι t) := by
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨hc, hr⟩ := mem_product_iff_columns_rows.1 (mem_right_pullback_iff.1 hy)
    choose z _ hz using fun i =>
      Sub.variable_pow_eq_sum_iff_map.1 (hT ▸ (mem_right_pullback_iff.2 (hr i) : (fun q : μ × κ => y ((i, q.1), q.2)) ∈ (flat T).1))
    refine ⟨fun p => z p.1 p.2, Sub.mem_weighted_product_iff.2 fun j => ?_, funext fun p => ?_⟩
    · convert matrix_action_mem_of_maps_le (A := A) (s j) (z := fun i q => y ((i, q.1), q.2)) fun q => mem_lift_subspace_iff.1 (hc q.1) q.2
      rw [← one_matrix_action (R := K) (z _), ← h, ← matrix_action_comp_1, hz]; rfl
    · exact congrFun ((arithmetic_action_block_diagonal_lift t (fun p => z p.1 p.2) p.1.1).trans (hz p.1.1)) (p.1.2, p.2)
  · rintro ⟨z, hz, rfl⟩
    refine mem_right_pullback_iff.2 (mem_product_iff_columns_rows.2 ⟨fun m => mem_lift_subspace_iff.2 fun k => ?_, fun i => ?_⟩)
    · convert matrix_action_mem_of_maps_le (t (m, k)) fun j => Sub.mem_weighted_product_iff.1 hz j using 1
      exact funext fun i => congrFun (arithmetic_action_block_diagonal_lift t z i) (m, k)
    · have : (fun q : μ × κ => arithmeticAction_1 M.W (block_diagonal_lift ι t) z ((i, q.1), q.2)) ∈ (flat T).1 := by
        rw [hT]; exact ⟨_, trivial, (arithmetic_action_block_diagonal_lift t z i).symm⟩
      exact mem_right_pullback_iff.1 this

theorem eventually_bounded_ratio_1 (ρ : Type) [Fintype ρ] (A : M.Sub ι) :
    eta_100 (M := M) (Sub.wei_100 fun _ : ρ => A) = Fintype.card ρ * eta_100 A := by
  simp [product_dimension_eq_sum]

theorem measure_map_of_injective (t : Matrix μ ι K) (h : ∀ x, arithmeticAction_1 M.W t x = 0 → x = 0) (A : M.Sub ι) :
    eta_100 (M := M) (A.map t) = eta_100 A := by
  have e : Sub.exi_108 t (⊥ : M.Sub μ) = ⊥ := Sub.ext fun x => by
    simpa [Sub.mem_bot_of_empty_variables, Sub.mem_matrix_preimage_iff] using ⟨h x, fun hx => hx ▸ map_zero _⟩
  rw [weight_eq_map_add_inf_ker t A, e, inf_bot_eq, bottom_weight_eq_zero, add_zero]

theorem multiplier_of_split_image (h : s * t = 1) (A : M.Sub ι) {T : (M.toint_102.exists_joint_modular_model κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    eta_100 (M := M) (flat ((lift_subspace κ A).sum_bilinear_columns_mul_transpose T)) = Fintype.card ρ * eta_100 A := by
  rw [tensor_eq_map_product h A hT, measure_map_of_injective _ (fun z hz => funext fun p => congrFun (eq_zero_of_left_inverse_action h _
    ((arithmetic_action_block_diagonal_lift t z p.1).symm.trans (funext fun q => congrFun hz _))) p.2), eventually_bounded_ratio_1]

theorem multiplier_of_left_inverse (h : s * t = 1) : eta_100 (M := M) (Sub.map t ⊤) = Fintype.card ρ * M.paired_integrals_eq_diagonal := by
  rw [measure_map_of_injective t (eq_zero_of_left_inverse_action h) ⊤, rank_top_eq_card]

def energy_gap_le_perturbed_norm_sq (M : Fin_101.{0} K) : Fin_101.{0} K := (M.exists_joint_modular_model (Fin 2)).small_range_specialization (1 / 2) (by norm_num)

theorem joint_model_multiplier_bound (A : (M.toint_102.exists_joint_modular_model (Fin 2)).Sub ι) : eta_100 (M := energy_gap_le_perturbed_norm_sq M) A = eta_100 (M := M) (flat A) / 2 :=
  (bounded_ratio_of_smul (M.exists_joint_modular_model (Fin 2)) (1 / 2) _ A).trans (by rw [multiplier_of_joint_subobject]; push_cast; ring)

def weighted_linear_operator (M : Fin_101.{0} K) : M.toint_102.Hom (energy_gap_le_perturbed_norm_sq M).toint_102 := joint_model_hom M.toint_102 (Fin 2)

theorem eventually_bounded_ratio_subspace (A : M.Sub ι) : eta_100 (M := energy_gap_le_perturbed_norm_sq M) ((weighted_linear_operator M).app ι A) = eta_100 A := by
  refine (joint_model_multiplier_bound (M := M) ((weighted_linear_operator M).app ι A)).trans ?_
  show eta_100 (flat (lift_subspace (Fin 2) A)) / 2 = _
  simp [flat_lift_subspace_eq_product, eventually_bounded_ratio_1]

theorem weighted_operator_range_independent (hM : M.paired_integrals_eq_diagonal = 1) {𝒰 : Set ((energy_gap_le_perturbed_norm_sq M).Sub Unit)}
    (h : ∀ f : Module.End K M.W, ∀ U ∈ 𝒰, U.UniformTestBounds (f.compLeft (Fin 2))) :
    Indep (Set.range ((weighted_linear_operator M).app Unit)) 𝒰 := by
  intro ι' μ' _ _ S T hS hT
  obtain ⟨A, -, rfl⟩ := exists_generated_sublattice_preimage (weighted_linear_operator M) (𝒱 := Set.univ) (𝒰 := Set.range ((weighted_linear_operator M).app Unit))
    (fun U hU => let ⟨V, e⟩ := hU; ⟨V, trivial, e⟩) hS
  obtain ⟨r, t, s, hst, e⟩ := exists_split_matrix_representation (flat T).1 fun f x hx =>
    GeneratedSublattice.der_100 (h f) hT (fun m k => x (m, k)) hx
  have hT' : flat T = Sub.map t ⊤ := Subtype.ext e
  rw [eventually_bounded_ratio_subspace, joint_model_multiplier_bound (M := M) T, joint_model_multiplier_bound (M := M) (((weighted_linear_operator M).app ι' A).sum_bilinear_columns_mul_transpose T)]
  change eta_100 (flat ((lift_subspace (Fin 2) A).sum_bilinear_columns_mul_transpose T)) / 2 = _
  rw [multiplier_of_split_image hst A hT', hT', multiplier_of_left_inverse hst, hM]; ring
end Ari_102.PrimeLocalAnalysis.ModularMatrixActions
