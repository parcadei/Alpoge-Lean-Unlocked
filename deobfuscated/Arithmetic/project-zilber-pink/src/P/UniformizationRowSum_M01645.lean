module
public import P.ModularEstimateOfDomination_M58996
import P.SumCharacterMap_M52599
import P.EventuallyNormSubFderivLeSecondVariabl_M49789
import P.FinitePolynomialSystemEstimate_M25480
import P.ExistsUniformTraceBound_M30734
import P.MeasureComplFundamentalInterval_M70446
import P.BoundedAndZeroSmul_M44795
import P.ExistsExponentialCountingParameters_M52070

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : characteristic_locus → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → ℕ → ℝ → ℝ≥0} {F : characteristic_locus → σ → ZMod (p ^ n)}

private theorem exists_bounded_additive_pairing_cone (hF : siegel_uniformization_1 F) : ∃ ℒ : Set W.M.F, AdditivePairingCone ℒ ∧
    (∀ α x, Cone (S.exists_finite_bihomogeneous_relations n (fun ω => F ω α)) x → x ∈ ℒ) ∧ (∀ x ∈ ℒ, mem_polar_cone_1 x ∧ bou_100 F x) ∧
    ∀ α α' x x', α ≠ α' → Cone (S.exists_finite_bihomogeneous_relations n (fun ω => F ω α)) x → Cone (S.exists_finite_bihomogeneous_relations n (fun ω => F ω α')) x' →
      matrix_family_bilinear_form x x' = 0 :=
  S.exists_additive_pairing_cone_2 (E := fun α ω => F ω α) hF

omit [W.IsDense] in
private theorem uniformization_row_sum (hF : siegel_uniformization_1 F) (α : σ) : siegel_uniformization_1 fun ω => F ω α :=
  ((joint_iff_marginals_and_independence (E := fun α ω => F ω α)).1 hF).1 α

omit [W.IsDense] in
private theorem quadratic_form_sub (x y : W.M.F) : dist x y ^ 2 = matrix_family_bilinear_form x x + matrix_family_bilinear_form y y - 2 * matrix_family_bilinear_form x y := by
  simp only [matrix_family_bilinear_form, dist_self]
  ring

private def coordinate_triple_equiv : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) where
  toFun q := Sum.elim (q.1 + q.2) q.2
  invFun f := (fun α => f (Sum.inl α) - f (Sum.inr α), fun α => f (Sum.inr α))
  left_inv q := by ext <;> simp
  right_inv f := by ext (_ | _) <;> simp

private def residue_pair_sum_equiv : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) :=
  (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm

private theorem uniformization_pair_1 {E E' : characteristic_locus → σ → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 E E')) (α : σ) :
    siegel_uniformization_1 (exi_114 (fun ω => E ω α) fun ω => E' ω α) :=
  h.comp (prime_condition_of_surjective ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

private theorem uniformization_distinct_pair (hF : siegel_uniformization_1 F) {α γ : σ} (hαγ : α ≠ γ) :
    siegel_uniformization_1 (exi_114 (fun ω => F ω α) fun ω => F ω γ) :=
  hF.comp (prime_condition_of_surjective ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) γ)) fun q =>
      ⟨Function.update (fun _ => q.2) α q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hαγ.symm])⟩)

private def gal_200 {α γ : σ} (hαγ : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (c : ZMod (p ^ n)) :
    (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) where
  toFun x := Function.update x α (β * x α + c * x γ)
  invFun x := Function.update x α ((β⁻¹ : (ZMod (p ^ n))ˣ) * (x α - c * x γ))
  left_inv x := by
    funext j
    rcases eq_or_ne j α with rfl | hj
    · simp [Function.update_of_ne hαγ.symm]
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    rcases eq_or_ne j α with rfl | hj
    · simp [Function.update_of_ne hαγ.symm]
    · simp [Function.update_of_ne hj]

omit [W.IsDense] in
private theorem pairing_self_eq_norm_sq (x : W.M.F) : matrix_family_bilinear_form x x = isi_100 x ^ 2 := by
  simp only [matrix_family_bilinear_form, dist_self]
  ring

private theorem real_line_measure_univ_1 : (rea_101 p).real Set.univ = Real.log p := by
  have h1 : (rea_101 p).real Set.univ = ((rea_101 p).map Real.log).real Set.univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply Real.measurable_log MeasurableSet.univ,
      Set.preimage_univ]
  have exh_100 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [h1, PrimeMeasureBounds_6.map_log_real_line_measure, measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ico, zero_add, sub_zero, ENNReal.toReal_ofReal exh_100]

theorem equivariant_of_nonnegative_bounds (hA : ∀ α, nonnegative_function_family_bound n (A α)) : EquivariantFiltrationAssignment (homogeneous_mem_span_of_degree_gt S n A) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · simp only [homogeneous_mem_span_of_degree_gt, smul_finset_sum_character_1]
    exact finset_sum_character_congr_1 fun α _ => (equivariant_sum_filtration_increments S (hA α)).eqv g _ (uniformization_row_sum hE α)
  · obtain ⟨ℒ, h_arg_13434, hmem, hN, -⟩ := exists_bounded_additive_pairing_cone S hE
    exact (hN _ (h_arg_13434.finset_sum_mem_cone fun α _ => hmem α _ (cone_of_nonnegative_family S (hA α)))).1

theorem bounded_parameter_of_uniform (hA : ∀ α, nonnegative_function_family_bound n (A α)) (hF : siegel_uniformization_1 F) : bou_100 F (homogeneous_mem_span_of_degree_gt S n A F) := by
  obtain ⟨ℒ, h_arg_13434, hmem, hN, -⟩ := exists_bounded_additive_pairing_cone S hF
  exact (hN _ (h_arg_13434.finset_sum_mem_cone fun α _ => hmem α _ (cone_of_nonnegative_family S (hA α)))).2

theorem weighted_construction_add (hA : ∀ α, nonnegative_function_family_bound n (A α)) (hB : ∀ α, nonnegative_function_family_bound n (B α)) (hF : siegel_uniformization_1 F) :
    homogeneous_mem_span_of_degree_gt S n (A + B) F = homogeneous_mem_span_of_degree_gt S n A F ⊞₂ homogeneous_mem_span_of_degree_gt S n B F := by
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := exists_bounded_additive_pairing_cone S hF
  refine Eq.trans ?_ (h_arg_13434.pair_finset_sum (fun α _ => hmem α _ (cone_of_nonnegative_family S (hA α))) fun α _ => hmem α _ (cone_of_nonnegative_family S (hB α)))
  exact finset_sum_character_congr_1 fun α _ => add_head_shift S (hA α) (hB α) (uniformization_row_sum hF α)

theorem weighted_span_nnreal_smul (hA : ∀ α, nonnegative_function_family_bound n (A α)) (t : ℝ≥0) (hF : siegel_uniformization_1 F) :
    homogeneous_mem_span_of_degree_gt S n (t • A) F = t • homogeneous_mem_span_of_degree_gt S n A F := by
  simp only [homogeneous_mem_span_of_degree_gt, smul_finset_sum_character]
  exact finset_sum_character_congr_1 fun α _ => sum_filtration_increments_smul S (hA α) t (uniformization_row_sum hF α)

theorem bilinear_form_eq_sum (hA : ∀ α, nonnegative_function_family_bound n (A α)) (hB : ∀ α, nonnegative_function_family_bound n (B α)) (hF : siegel_uniformization_1 F) :
    matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n A F) (homogeneous_mem_span_of_degree_gt S n B F) = ∑ α, sum_100 p n (A α) (B α) := by
  obtain ⟨ℒ, h_arg_13434, hmem, -, h_loc_2977⟩ := exists_bounded_additive_pairing_cone S hF
  simp only [homogeneous_mem_span_of_degree_gt]
  rw [h_arg_13434.exists_compatible_parameter_fibers (fun α _ => hmem α _ (cone_of_nonnegative_family S (hA α))) fun α _ => hmem α _ (cone_of_nonnegative_family S (hB α))]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single α (fun β _ hβ => h_loc_2977 α β _ _ (Ne.symm hβ) (cone_of_nonnegative_family S (hA α)) (cone_of_nonnegative_family S (hB β)))
    (by simp)]
  exact bilinear_sum_filtration_increments S (hA α) (hB α) (uniformization_row_sum hF α)

theorem squared_distance_eq_sum (hA : ∀ α, nonnegative_function_family_bound n (A α)) (hB : ∀ α, nonnegative_function_family_bound n (B α)) (hF : siegel_uniformization_1 F) :
    dist (homogeneous_mem_span_of_degree_gt S n A F) (homogeneous_mem_span_of_degree_gt S n B F) ^ 2 = ∑ α, subspace_comparison p n (A α) (B α) := by
  rw [quadratic_form_sub, bilinear_form_eq_sum S hA hA hF, bilinear_form_eq_sum S hB hB hF, bilinear_form_eq_sum S hA hB hF, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hα := uniformization_row_sum hF α
  rw [← dist_sq_filtration_sums S (hA α) (hB α) hα, quadratic_form_sub, bilinear_sum_filtration_increments S (hA α) (hA α) hα, bilinear_sum_filtration_increments S (hB α) (hB α) hα,
    bilinear_sum_filtration_increments S (hA α) (hB α) hα]

theorem sum_type_family_decomposition {τ : Type} [Fintype τ] [DecidableEq τ] {A : σ ⊕ τ → ℕ → ℝ → ℝ≥0}
    {F : characteristic_locus → σ ⊕ τ → ZMod (p ^ n)} (hA : ∀ α, nonnegative_function_family_bound n (A α)) (hF : siegel_uniformization_1 F) :
    homogeneous_mem_span_of_degree_gt S n A F = homogeneous_mem_span_of_degree_gt S n (fun α => A (Sum.inl α)) (fun ω α => F ω (Sum.inl α)) ⊞₂
      homogeneous_mem_span_of_degree_gt S n (fun α => A (Sum.inr α)) (fun ω α => F ω (Sum.inr α)) := by
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := exists_bounded_additive_pairing_cone S hF
  have hu : ∀ α, sum_filtration_increments S n (A α) (fun ω => F ω α) ∈ ℒ := fun α => hmem α _ (cone_of_nonnegative_family S (hA α))
  have huniv : (Finset.univ : Finset (σ ⊕ τ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  simp only [homogeneous_mem_span_of_degree_gt]
  rw [huniv, h_arg_13434.disjoint_union_character (Finset.disjoint_map_inl_map_inr _ _) (fun i _ => hu i),
    h_arg_13434.sum_character_map _ (fun i _ => hu _), h_arg_13434.sum_character_map _ (fun i _ => hu _)]
  rfl

theorem witness_update_of_weight_le (hA : ∀ α, nonnegative_function_family_bound n (A α)) {α γ : σ} (hαγ : α ≠ γ) (i : Fin 2)
    (h : ∀ m, ∀ μ ∈ ima_100 p, A α (m + i) μ ≤ A γ m μ) (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (hF : siegel_uniformization_1 F) :
    homogeneous_mem_span_of_degree_gt S n A (fun ω => Function.update (F ω) α (β * F ω α + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * F ω γ)) =
      homogeneous_mem_span_of_degree_gt S n A F := by
  set c : ZMod (p ^ n) := (p : ZMod (p ^ n)) ^ (i : ℕ) * χ with hc
  have hF' : siegel_uniformization_1 fun ω => gal_200 hαγ β c (F ω) := hF.comp (uniform_fibers_of_equiv _)
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := exists_bounded_additive_pairing_cone S hF
  obtain ⟨ℒ', h_arg_4608, h_loc_11548, -, -⟩ := exists_bounded_additive_pairing_cone S hF'
  have hγ' : (fun ω => gal_200 hαγ β c (F ω) γ) = fun ω => F ω γ :=
    funext fun ω => Function.update_of_ne hαγ.symm _ _
  have hα' : (fun ω => gal_200 hαγ β c (F ω) α) = fun ω => (β : ZMod (p ^ n)) * F ω α + c * F ω γ :=
    funext fun ω => Function.update_self _ _ _
  show prime_power_fiber_scaling_finset_sum Finset.univ (fun j => sum_filtration_increments S n (A j) fun ω => gal_200 hαγ β c (F ω) j) =
    prime_power_fiber_scaling_finset_sum Finset.univ fun j => sum_filtration_increments S n (A j) fun ω => F ω j
  rw [h_arg_4608.sum_eq_pair_add_sum_erase hαγ (fun j => h_loc_11548 j _ (cone_of_nonnegative_family S (hA j))), h_arg_13434.sum_eq_pair_add_sum_erase hαγ (fun j => hmem j _ (cone_of_nonnegative_family S (hA j)))]
  congr 1
  · rw [hα', hγ']
    exact filtration_sum_of_shift_le S (hA α) (hA γ) i h β χ (uniformization_distinct_pair hF hαγ)
  · exact finset_sum_character_congr_1 fun j hj => by
      rw [show (fun ω => gal_200 hαγ β c (F ω) j) = fun ω => F ω j from
        funext fun ω => Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) _ _]

theorem tower_pow_le (hA : ∀ α, nonnegative_function_family_bound n (A α)) (hB : ∀ α, nonnegative_function_family_bound n (B α))
    (h : ∀ α i, ∀ μ ∈ ima_100 p, A α i μ ≤ B α i μ) : Le (homogeneous_mem_span_of_degree_gt S n A) (homogeneous_mem_span_of_degree_gt S n B) := by
  intro E E' h_loc_108
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := exists_bounded_additive_pairing_cone S (F := fun ω => coordinate_triple_equiv (E ω, E' ω))
    (h_loc_108.comp (uniform_fibers_of_equiv coordinate_triple_equiv))
  obtain ⟨ℒ', h_arg_4608, h_loc_11548, -, -⟩ := exists_bounded_additive_pairing_cone S (F := fun ω => residue_pair_sum_equiv (E ω, E' ω))
    (h_loc_108.comp (uniform_fibers_of_equiv residue_pair_sum_equiv))
  refine (h_arg_13434.pair_finset_sum (s := Finset.univ) (u := fun α => sum_filtration_increments S n (A α) fun ω => E ω α + E' ω α)
    (v := fun α => sum_filtration_increments S n (B α) fun ω => E' ω α) (fun α _ => hmem (Sum.inl α) _ (cone_of_nonnegative_family S (hA α)))
    (fun α _ => hmem (Sum.inr α) _ (cone_of_nonnegative_family S (hB α)))).symm.trans (Eq.trans ?_ (h_arg_4608.pair_finset_sum
    (u := fun α => sum_filtration_increments S n (A α) fun ω => E ω α) (v := fun α => sum_filtration_increments S n (B α) fun ω => E' ω α)
    (fun α _ => h_loc_11548 (Sum.inl α) _ (cone_of_nonnegative_family S (hA α))) (fun α _ => h_loc_11548 (Sum.inr α) _ (cone_of_nonnegative_family S (hB α)))))
  exact finset_sum_character_congr_1 fun α _ => sum_filtration_increments_mono S (hA α) (hB α) (h α) _ _ (uniformization_pair_1 h_loc_108 α)

theorem family_le_scaled_matrix (hA : ∀ α, nonnegative_function_family_bound n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ ima_100 p, A α 0 μ ≤ ϱ) :
    Le (homogeneous_mem_span_of_degree_gt S n A) fun F => ϱ • witt_lift_matrix_condition W F := by
  intro E E' h_loc_108
  have hle_121 : siegel_uniformization_1 E' := by
    have := h_loc_108.comp (prime_condition_of_surjective (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
      fun x => ⟨(0, x), rfl⟩)
    exact this
  have h_loc_17884 : witt_lift_matrix_condition W E' = prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition W fun ω => E' ω α :=
    valuation_condition_joint_eq_sum (e := fun α ω => E' ω α) hle_121 Finset.univ fun ω ω' => by simp [funext_iff]
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := exists_bounded_additive_pairing_cone S (F := fun ω => coordinate_triple_equiv (E ω, E' ω))
    (h_loc_108.comp (uniform_fibers_of_equiv coordinate_triple_equiv))
  obtain ⟨ℒ', h_arg_4608, h_loc_11548, -, -⟩ := exists_bounded_additive_pairing_cone S (F := fun ω => residue_pair_sum_equiv (E ω, E' ω))
    (h_loc_108.comp (uniform_fibers_of_equiv residue_pair_sum_equiv))
  show homogeneous_mem_span_of_degree_gt S n A (fun ω => E ω + E' ω) ⊞₂ ϱ • witt_lift_matrix_condition W E' = homogeneous_mem_span_of_degree_gt S n A E ⊞₂ ϱ • witt_lift_matrix_condition W E'
  rw [h_loc_17884, smul_finset_sum_character]
  refine (h_arg_13434.pair_finset_sum (s := Finset.univ) (u := fun α => sum_filtration_increments S n (A α) fun ω => E ω α + E' ω α)
    (v := fun α => ϱ • witt_lift_matrix_condition W fun ω => E' ω α) (fun α _ => hmem (Sum.inl α) _ (cone_of_nonnegative_family S (hA α)))
    (fun α _ => h_arg_13434.smul ϱ _ (hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))))).symm.trans
    (Eq.trans ?_ (h_arg_4608.pair_finset_sum (u := fun α => sum_filtration_increments S n (A α) fun ω => E ω α)
    (v := fun α => ϱ • witt_lift_matrix_condition W fun ω => E' ω α) (fun α _ => h_loc_11548 (Sum.inl α) _ (cone_of_nonnegative_family S (hA α)))
    (fun α _ => h_arg_4608.smul ϱ _ (h_loc_11548 (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))))))
  exact finset_sum_character_congr_1 fun α _ => filtration_increments_le S (hA α) (h α) _ _ (uniformization_pair_1 h_loc_108 α)

theorem dist_homogeneous_span_le_entropy (hA : ∀ α, nonnegative_function_family_bound n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ ima_100 p, A α 0 μ ≤ ϱ)
    {F₁ F₂ : characteristic_locus → σ → ZMod (p ^ n)} (h₁ : siegel_uniformization_1 F₁) (h₂ : siegel_uniformization_1 F₂) :
    dist (homogeneous_mem_span_of_degree_gt S n A F₁) (homogeneous_mem_span_of_degree_gt S n A F₂) ≤ 4 * ϱ * √(H fun ω => F₁ ω - F₂ ω) := by
  simpa using dist_le_of_observable_family_close (equivariant_of_nonnegative_bounds S hA).eqv (valuation_le_iff_inv_mul_mem_comap.1 (family_le_scaled_matrix S hA h)) h₁ h₂

theorem uniform_family_integral_bound (hA : ∀ α, nonnegative_function_family_bound n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ ima_100 p, A α 0 μ ≤ ϱ) (hF : siegel_uniformization_1 F) :
    isi_100 (homogeneous_mem_span_of_degree_gt S n A F) ≤ ϱ * √(Fintype.card σ * n * Real.log p) := by
  have hL := real_line_measure_univ_1 (p := p)
  have exh_100 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hb : ∀ α i μ, (com_125.mat_100 p (A α i) μ : ℝ) ≤ ϱ := by
    intro α i μ
    have hanti : Antitone fun m => A α m μ := antitone_nat_of_succ_le fun m => (hA α).2.2.1 m μ
    by_cases hμ : μ ∈ ima_100 p
    · simp only [com_125.mat_100, Set.indicator, hμ, if_true]
      exact NNReal.coe_le_coe.2 ((hanti (Nat.zero_le i)).trans (h α μ hμ))
    · simp [com_125.mat_100, Set.indicator, hμ]
  have hg : ∀ α, sum_100 p n (A α) (A α) ≤ n * ((ϱ : ℝ) ^ 2 * Real.log p) := by
    intro α
    have hi : ∀ i, pri_101 p (com_125.mat_100 p (A α i)) (com_125.mat_100 p (A α i)) ≤ (ϱ : ℝ) ^ 2 * Real.log p := by
      intro i
      have hc : ∫ _μ, ((ϱ : ℝ) ^ 2) ∂rea_101 p = (ϱ : ℝ) ^ 2 * Real.log p := by
        simp only [integral_const, smul_eq_mul, ← measureReal_def, hL]
        ring
      rw [← hc]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
        (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
      have := hb α i μ
      have h0 := NNReal.coe_nonneg (com_125.mat_100 p (A α i) μ)
      dsimp only
      nlinarith
    calc sum_100 p n (A α) (A α) ≤ ∑ _i ∈ Finset.range n, (ϱ : ℝ) ^ 2 * Real.log p :=
          Finset.sum_le_sum fun i _ => hi i
      _ = n * ((ϱ : ℝ) ^ 2 * Real.log p) := by simp
  have hpos : 0 ≤ (Fintype.card σ : ℝ) * n * Real.log p := by positivity
  have hsq : isi_100 (homogeneous_mem_span_of_degree_gt S n A F) ^ 2 ≤ ((ϱ : ℝ) * √(Fintype.card σ * n * Real.log p)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpos, ← pairing_self_eq_norm_sq, bilinear_form_eq_sum S hA hA hF]
    calc ∑ α, sum_100 p n (A α) (A α) ≤ ∑ _α : σ, n * ((ϱ : ℝ) ^ 2 * Real.log p) :=
          Finset.sum_le_sum fun α _ => hg α
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  calc isi_100 (homogeneous_mem_span_of_degree_gt S n A F) = √(isi_100 (homogeneous_mem_span_of_degree_gt S n A F) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(((ϱ : ℝ) * √(Fintype.card σ * n * Real.log p)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq (by positivity)

end com_125.Cone
