module
public import P.MeasurableBoundedOfFamilyBound_M46427
public import P.CompareLocalMeasureProfiles_M31024
public import P.ExistsUniformTraceBound_M30734
import P.EventuallyNormSubFderivLeSecondVariabl_M49789
import P.InvariantFormMemBoundedCone_M35367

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

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}


private theorem uniformization_add_neg_pair {E E' : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E E')) :
    siegel_uniformization_1 (exi_114 (fun ω => E ω + E' ω) E') ∧ siegel_uniformization_1 (exi_114 E fun ω => -(E ω + E' ω)) := by
  refine ⟨PrimeIndexedMeasures.uniformization_add_left hE, ?_⟩
  have hf : Function.Involutive (fun x : ZMod (p ^ n) × ZMod (p ^ n) => (x.1, -(x.1 + x.2))) := by
    intro x
    ext <;> simp
  have h := PrimeIndexedMeasures.uniform_comp_bijective hE hf.bijective
  convert h using 1
  funext ω
  rfl

private theorem nonnegative_family_min_const (ha : nonnegative_function_family_bound n a) (θ : ℝ≥0) : nonnegative_function_family_bound n (fun i μ => min (a i μ) θ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨B, fun m μ => (min_le_left _ _).trans (hB m μ)⟩,
    fun m μ => min_le_min_right _ (hd m μ), fun m hm' => ?_⟩
  funext μ
  simp [hz m hm']

private theorem nonnegative_family_sub_const (ha : nonnegative_function_family_bound n a) (θ : ℝ≥0) : nonnegative_function_family_bound n (fun i μ => a i μ - θ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hd m μ) θ, fun m hm' => ?_⟩
  funext μ
  simp [hz m hm']

private theorem min_add_tsub_eq_self (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    ((fun i μ => min (a i μ) θ) + fun i μ => a i μ - θ) = a := by
  funext i μ
  simp only [Pi.add_apply]
  rcases le_total (a i μ) θ with h | h
  · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

private theorem pairing_min_tsub (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    sum_100 p n (fun i μ => min (a i μ) θ) (fun i μ => a i μ - θ) =
      (θ : ℝ) * paired_integrals_eq_diagonal p n (fun i μ => a i μ - θ) := by
  simp only [sum_100, paired_integrals_eq_diagonal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Ari_102.Pri_101.pri_101, Ari_102.Pri_101.prime_profile_value]
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [com_125.mat_100, Set.indicator]
  split_ifs
  · rcases le_total (a i μ) θ with h | h
    · simp [tsub_eq_zero_of_le h]
    · simp [min_eq_right h]
  · simp

omit [W.IsDense] in
private theorem valuation_add_neg_add (E E' : characteristic_locus → ZMod (p ^ n)) :
    witt_lift_matrix_condition W (fun ω => E ω + -(E ω + E' ω)) = witt_lift_matrix_condition W E' := by
  have h : (fun ω => E ω + -(E ω + E' ω)) = fun ω => -E' ω := funext fun ω => by abel
  rw [h]
  exact valuation_matrix_eq_of_same_fibers (fun ω ω' hω => by simp [hω]) (fun ω ω' hω => by simpa using hω)

private theorem moment_bound_of_distinct {A B C Isr_100 exists_uniform_factorial_threshold gy homogeneous_relation_matrix my f f' t u : ℝ} (h1 : A + t * (homogeneous_relation_matrix + t * f) ≤ B)
    (h2 : exists_uniform_factorial_threshold + t * homogeneous_relation_matrix + (u ^ 2 * f' + u * my) + C ≤ A) (h3 : u * my + Isr_100 ≤ C) (h4 : gy ≤ Isr_100) :
    exists_uniform_factorial_threshold + t ^ 2 * f + 2 * t * homogeneous_relation_matrix + (gy + u ^ 2 * f' + 2 * u * my) ≤ B := by
  nlinarith

private theorem nonpos_of_midpoint_sq_bound {l r d : ℝ} (_hd : 0 ≤ d) (h1 : l ≤ r) (h2 : r ≤ (l + r - d ^ 2) / 2) : d ≤ 0 := by
  nlinarith

private theorem exists_bounded_polar_family {τ : Type} [Fintype τ] [DecidableEq τ] {G : characteristic_locus → τ → ZMod (p ^ n)} (hG : siegel_uniformization_1 G) :
    ∃ ℒ : Set W.M.F, AdditivePairingCone ℒ ∧ (∀ α x, Cone (S.exists_finite_bihomogeneous_relations n (fun ω => G ω α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, mem_polar_cone_1 x ∧ bou_100 G x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.exists_finite_bihomogeneous_relations n (fun ω => G ω α)) x → Cone (S.exists_finite_bihomogeneous_relations n (fun ω => G ω α')) x' →
        matrix_family_bilinear_form x x' = 0 :=
  S.exists_additive_pairing_cone_2 (E := fun α ω => G ω α) hG

omit [W.IsDense] in
private theorem siegel_uniformization_coord {τ : Type} [Fintype τ] [DecidableEq τ] {G : characteristic_locus → τ → ZMod (p ^ n)} (hG : siegel_uniformization_1 G)
    (α : τ) : siegel_uniformization_1 fun ω => G ω α :=
  ((joint_iff_marginals_and_independence (E := fun α ω => G ω α)).1 hG).1 α

private def pair_to_sum_function_equiv : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) where
  toFun q := Sum.elim (q.1 + q.2) q.2
  invFun f := (fun α => f (Sum.inl α) - f (Sum.inr α), fun α => f (Sum.inr α))
  left_inv q := by ext <;> simp
  right_inv f := by ext (_ | _) <;> simp

private def basis_residue_pair_sum : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) :=
  (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm

private def pair_to_product_function_equiv : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n) × ZMod (p ^ n)) where
  toFun q α := (q.1 α, q.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [W.IsDense] in
private theorem uniformization_pair_apply {E E' : characteristic_locus → σ → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 E E')) (α : σ) :
    siegel_uniformization_1 (exi_114 (fun ω => E ω α) fun ω => E' ω α) :=
  h.comp (prime_condition_of_surjective ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

theorem filtration_sum_translate (ha : nonnegative_function_family_bound n a) {θ T : ℝ≥0} (hT : ∀ μ ∈ ima_100 p, a 0 μ ≤ T) {E' : characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 (exi_114 E E')) :
    (sum_filtration_increments S n a (fun ω => E ω + E' ω) ⊞₂ θ • witt_lift_matrix_condition W E') ⊞₂ T • witt_lift_matrix_condition W E =
      (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ T • witt_lift_matrix_condition W E) ⊞₂
        (sum_filtration_increments S n (fun i μ => a i μ - θ) E' ⊞₂ θ • witt_lift_matrix_condition W E') := by
  obtain ⟨hpX, h_loc_6042⟩ := uniformization_add_neg_pair hE
  have h_loc_6058 := nonnegative_family_min_const ha θ
  have h_loc_8720 := nonnegative_family_sub_const ha θ
  have successor_subspace : siegel_uniformization_1 E := hE.exists_level_three_translate
  have h_loc_3626 : siegel_uniformization_1 E' := hE.snd
  have h_loc_6993 : siegel_uniformization_1 (fun ω => E ω + E' ω) := hpX.exists_level_three_translate
  have h_loc_13662 : Indep E E' := hE.alg_100
  have h_loc_23902 : Indep (fun ω => E ω + E' ω) E' := hpX.alg_100
  have h_loc_20774 : mem_polar_cone_1 (witt_lift_matrix_condition W E) := mem_polar_cone_of_local successor_subspace.1
  have arithmetic_parameter_bound_3 : bou_100 E (witt_lift_matrix_condition W E) := bounded_parameter_set_of_loc successor_subspace.1
  have h_loc_1553 : mem_polar_cone_1 (witt_lift_matrix_condition W E') := mem_polar_cone_of_local h_loc_3626.1
  have h_loc_11383 : bou_100 E' (witt_lift_matrix_condition W E') := bounded_parameter_set_of_loc h_loc_3626.1
  have total_degree_X_and_coeff_le_one := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (fun ω => E ω + E' ω)
  have block_matrix_complexity_bound := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) E
  have h_loc_14396 := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) E'
  have h_loc_3538 : bou_100 E (T • witt_lift_matrix_condition W E) := block_matrix_complexity_bound.1.smul T _ arithmetic_parameter_bound_3
  have h_loc_21349 : bou_100 E' (θ • witt_lift_matrix_condition W E') := h_loc_14396.1.smul θ _ h_loc_11383
  have hxE := And.intro ((equivariant_sum_filtration_increments S h_loc_6058).preserved_under_nonneg_shift E successor_subspace) ((equivariant_sum_filtration_increments S h_loc_6058).eqv.exists_base_coordinates_of_galois_stable_line successor_subspace)
  have h_loc_23044 := And.intro ((equivariant_sum_filtration_increments S h_loc_6058).preserved_under_nonneg_shift _ h_loc_6993) ((equivariant_sum_filtration_increments S h_loc_6058).eqv.exists_base_coordinates_of_galois_stable_line h_loc_6993)
  have h_loc_20036 := And.intro ((equivariant_sum_filtration_increments S h_loc_8720).preserved_under_nonneg_shift _ h_loc_6993) ((equivariant_sum_filtration_increments S h_loc_8720).eqv.exists_base_coordinates_of_galois_stable_line h_loc_6993)
  have h_loc_22655 := And.intro ((equivariant_sum_filtration_increments S h_loc_8720).preserved_under_nonneg_shift E' h_loc_3626) ((equivariant_sum_filtration_increments S h_loc_8720).eqv.exists_base_coordinates_of_galois_stable_line h_loc_3626)
  have h_loc_23074 : mem_polar_cone_1 (sum_filtration_increments S n a fun ω => E ω + E' ω) := (equivariant_sum_filtration_increments S ha).preserved_under_nonneg_shift _ h_loc_6993
  have pol_113 : Ari_102.Pri_101.Cone (S.exists_finite_bihomogeneous_relations n E) (witt_lift_matrix_condition W E) := Ari_102.Pri_101.Cone.gen (Or.inr (Or.inr rfl))
  have h_loc_10867 : Ari_102.Pri_101.Cone (S.exists_finite_bihomogeneous_relations n E') (witt_lift_matrix_condition W E') := Ari_102.Pri_101.Cone.gen (Or.inr (Or.inr rfl))
  have h_loc_6811 := (S.cone_additive_and_bounded successor_subspace).2 _ (Ari_102.Pri_101.Cone.box (cone_of_nonnegative_family S h_loc_6058) (Ari_102.Pri_101.Cone.smul T pol_113))
  have h_loc_2033 := (S.cone_additive_and_bounded successor_subspace).2 _
    (Ari_102.Pri_101.Cone.box (Ari_102.Pri_101.Cone.box (cone_of_nonnegative_family S h_loc_6058) (Ari_102.Pri_101.Cone.smul T pol_113)) (cone_of_nonnegative_family S h_loc_6058))
  have h_loc_19481 := (S.cone_additive_and_bounded h_loc_3626).2 _
    (Ari_102.Pri_101.Cone.box (cone_of_nonnegative_family S h_loc_8720 (E := E')) (Ari_102.Pri_101.Cone.smul θ h_loc_10867))
  have constraint_indicator_product : sum_filtration_increments S n a (fun ω => E ω + E' ω) =
      sum_filtration_increments S n (fun i μ => min (a i μ) θ) (fun ω => E ω + E' ω) ⊞₂
        sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) := by
    have h := add_head_shift S h_loc_6058 h_loc_8720 h_loc_6993
    rwa [min_add_tsub_eq_self] at h
  have joint_observable_filtration : sum_filtration_increments S n (fun i μ => min (a i μ) θ) (fun ω => E ω + E' ω) ⊞₂ θ • witt_lift_matrix_condition W E' =
      sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • witt_lift_matrix_condition W E' :=
    filtration_shift_eq S id h_loc_6058 (fun μ _ => min_le_right _ _) successor_subspace h_loc_13662
  have binary_cubic_value_1 : sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • witt_lift_matrix_condition W E =
      sum_filtration_increments S n (fun i μ => a i μ - θ) E' ⊞₂ T • witt_lift_matrix_condition W E := by
    have h := filtration_shift_eq S id h_loc_8720 (ϱ := T) (fun μ hμ => tsub_le_self.trans (hT μ hμ)) h_loc_3626 h_loc_13662.symm
    have hX : (fun ω => E' ω + id (E ω)) = fun ω => E ω + E' ω := funext fun ω => add_comm _ _
    rwa [hX] at h
  have dedekind_weierstrass_of_integrality : filtration_level_condition_bounded_filtration_map E (sum_filtration_increments S n a (fun ω => E ω + E' ω) ⊞₂ θ • witt_lift_matrix_condition W E') =
      sum_filtration_increments S n (fun i μ => min (a i μ) θ) E := by
    have h := equivariant_transport_eq (W := W) (equivariant_sum_filtration_increments S ha).eqv θ h_loc_6042
    rw [cell_multiplier_filtration S ha θ successor_subspace, sum_filtration_increments_neg S ha h_loc_6993, valuation_add_neg_add] at h
    exact h.symm
  have analytic_polynomial_hypothesis_1 : matrix_family_bilinear_form (sum_filtration_increments S n a (fun ω => E ω + E' ω) ⊞₂ θ • witt_lift_matrix_condition W E') (witt_lift_matrix_condition W E) ≤
      matrix_family_bilinear_form (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E) (witt_lift_matrix_condition W E) := by
    rw [← dedekind_weierstrass_of_integrality]
    exact (closed_cone_projection_spec block_matrix_complexity_bound.1 block_matrix_complexity_bound.2 _).2.2.1 _ arithmetic_parameter_bound_3
  have Hp : sum_filtration_increments S n a (fun ω => E ω + E' ω) ⊞₂ θ • witt_lift_matrix_condition W E' =
      (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • witt_lift_matrix_condition W E') ⊞₂
        sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) := by
    have h := (polar_cone_of_indep h_loc_23902 h_loc_23044.1 h_loc_20036.1 (by rw [← constraint_indicator_product]; exact h_loc_23074) h_loc_23044.2 h_loc_20036.2 h_loc_21349 h_loc_14396.1.zero).2.2
    rw [box_zero_eq_top, box_zero_eq_top] at h
    rw [constraint_indicator_product, ← h, joint_observable_filtration]
  have finite_permutation_bound : (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ T • witt_lift_matrix_condition W E) ⊞₂
        (sum_filtration_increments S n (fun i μ => a i μ - θ) E' ⊞₂ θ • witt_lift_matrix_condition W E') =
      (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • witt_lift_matrix_condition W E') ⊞₂
        (sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • witt_lift_matrix_condition W E) := by
    have h := (polar_cone_of_indep h_loc_13662 hxE.1 (h_loc_20774.smul T) h_loc_6811.1 hxE.2 h_loc_3538 h_loc_21349 h_loc_22655.2).2.2
    rw [binary_sum_comm (sum_filtration_increments S n (fun i μ => a i μ - θ) E'), ← h, binary_sum_comm (T • witt_lift_matrix_condition W E), binary_cubic_value_1]

  have h_loc_16822 := (S.cone_additive_and_bounded successor_subspace).1
  have h_loc_3496 := (S.cone_additive_and_bounded h_loc_3626).1
  have h_loc_7645 : sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ∈ {z | Ari_102.Pri_101.Cone (S.exists_finite_bihomogeneous_relations n E) z} := cone_of_nonnegative_family S h_loc_6058
  have h_mem_750 : T • witt_lift_matrix_condition W E ∈ {z | Ari_102.Pri_101.Cone (S.exists_finite_bihomogeneous_relations n E) z} := Ari_102.Pri_101.Cone.smul T pol_113
  have mF : witt_lift_matrix_condition W E ∈ {z | Ari_102.Pri_101.Cone (S.exists_finite_bihomogeneous_relations n E) z} := pol_113
  have h_loc_24160 : sum_filtration_increments S n (fun i μ => a i μ - θ) E' ∈ {z | Ari_102.Pri_101.Cone (S.exists_finite_bihomogeneous_relations n E') z} := cone_of_nonnegative_family S h_loc_8720 (E := E')
  have h_mem_915 : θ • witt_lift_matrix_condition W E' ∈ {z | Ari_102.Pri_101.Cone (S.exists_finite_bihomogeneous_relations n E') z} := Ari_102.Pri_101.Cone.smul θ h_loc_10867
  have e1 : isi_100 (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E) ^ 2 = sum_100 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) := by rw [← pairing_self_eq_norm_sq, bilinear_sum_filtration_increments S h_loc_6058 h_loc_6058 successor_subspace]
  have e2 : isi_100 (sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ^ 2 = sum_100 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by rw [← pairing_self_eq_norm_sq, bilinear_sum_filtration_increments S h_loc_8720 h_loc_8720 h_loc_6993]
  have h_loc_9570 : isi_100 (sum_filtration_increments S n (fun i μ => a i μ - θ) E') ^ 2 = sum_100 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by rw [← pairing_self_eq_norm_sq, bilinear_sum_filtration_increments S h_loc_8720 h_loc_8720 h_loc_3626]
  have spe_100 : matrix_family_bilinear_form (witt_lift_matrix_condition W E) (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E) = paired_integrals_eq_diagonal p n (fun i μ => min (a i μ) θ) := filtration_pairing_eq_diagonal_1 S h_loc_6058 successor_subspace
  have finite_prime_condition_of_max_valuation_diff : matrix_family_bilinear_form (witt_lift_matrix_condition W E') (sum_filtration_increments S n (fun i μ => a i μ - θ) E') = paired_integrals_eq_diagonal p n (fun i μ => a i μ - θ) := filtration_pairing_eq_diagonal_1 S h_loc_8720 h_loc_3626
  have integral_polynomial_hypothesis_of_aux_conditions : matrix_family_bilinear_form (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E) (witt_lift_matrix_condition W E') = 0 := by
    simpa using PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h_loc_13662 hxE.1 hxE.2 h_loc_14396.1.zero h_loc_11383
  have eval_zero_combination_eq_sq : matrix_family_bilinear_form (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • witt_lift_matrix_condition W E') (sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) = (θ : ℝ) * paired_integrals_eq_diagonal p n (fun i μ => a i μ - θ) := by
    rw [← joint_observable_filtration, binary_sum_comm, PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h_loc_23902.symm (h_loc_1553.smul θ) h_loc_21349 h_loc_23044.2 h_loc_20036.2, bilinear_sum_filtration_increments S h_loc_6058 h_loc_8720 h_loc_6993,
      pairing_min_tsub]
  have h_loc_14860 : matrix_family_bilinear_form (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ T • witt_lift_matrix_condition W E) (sum_filtration_increments S n (fun i μ => a i μ - θ) E' ⊞₂ θ • witt_lift_matrix_condition W E') = 0 := by
    simpa using PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h_loc_13662 h_loc_6811.1 h_loc_6811.2 h_loc_14396.1.zero h_loc_19481.2
  have differential_control_of_integrality : matrix_family_bilinear_form ((sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ T • witt_lift_matrix_condition W E) ⊞₂ (sum_filtration_increments S n (fun i μ => a i μ - θ) E' ⊞₂ θ • witt_lift_matrix_condition W E')) (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • witt_lift_matrix_condition W E') = matrix_family_bilinear_form (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ T • witt_lift_matrix_condition W E) (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E) + matrix_family_bilinear_form (sum_filtration_increments S n (fun i μ => a i μ - θ) E' ⊞₂ θ • witt_lift_matrix_condition W E') (θ • witt_lift_matrix_condition W E') :=
    (polar_cone_of_indep h_loc_13662 h_loc_6811.1 hxE.1 h_loc_2033.1 h_loc_6811.2 hxE.2 h_loc_19481.2 h_loc_21349).2.1
  have field_condition_of_matrix_valuation : matrix_family_bilinear_form (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ T • witt_lift_matrix_condition W E) (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E) = sum_100 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) * paired_integrals_eq_diagonal p n (fun i μ => min (a i μ) θ) := by
    rw [matrix_family_pairing_comm, h_loc_16822.add _ h_loc_7645 _ h_mem_750 _ h_loc_7645, pairing_self_eq_norm_sq, e1, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm, spe_100]
  have frame_sub_ne_zero : matrix_family_bilinear_form (sum_filtration_increments S n (fun i μ => a i μ - θ) E' ⊞₂ θ • witt_lift_matrix_condition W E') (θ • witt_lift_matrix_condition W E') = (θ : ℝ) ^ 2 * isi_100 (witt_lift_matrix_condition W E') ^ 2 + (θ : ℝ) * paired_integrals_eq_diagonal p n (fun i μ => a i μ - θ) := by
    rw [matrix_family_pairing_comm, h_loc_3496.add _ h_loc_24160 _ h_mem_915 _ h_mem_915, bilinear_form_smul_left, finite_prime_condition_of_max_valuation_diff, bilinear_form_smul_invariant, pairing_self_eq_norm_sq]
    ring
  have h_loc_8636 : sum_100 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) ≤ matrix_family_bilinear_form (sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • witt_lift_matrix_condition W E) := by
    have h1 := pairing_box_add_of_opposite (sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • witt_lift_matrix_condition W E)
    have h2 : 0 ≤ matrix_family_bilinear_form (sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • witt_lift_matrix_condition W E) := by
      rw [matrix_family_bilinear_form_smul_right]
      exact mul_nonneg T.2 (pairing_increments_nonneg S h_loc_8720 h_loc_6993 (bou_100.parameter_condition_of_local arithmetic_parameter_bound_3 successor_subspace.1))
    rw [pairing_self_eq_norm_sq, e2] at h1
    linarith
  have h_loc_20796 : matrix_family_bilinear_form ((sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ T • witt_lift_matrix_condition W E) ⊞₂ (sum_filtration_increments S n (fun i μ => a i μ - θ) E' ⊞₂ θ • witt_lift_matrix_condition W E')) (witt_lift_matrix_condition W E) = paired_integrals_eq_diagonal p n (fun i μ => min (a i μ) θ) + (T : ℝ) * isi_100 (witt_lift_matrix_condition W E) ^ 2 := by
    rw [binary_sum_comm, PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h_loc_13662.symm h_loc_19481.1 h_loc_19481.2 h_loc_6811.2 arithmetic_parameter_bound_3, matrix_family_pairing_comm, h_loc_16822.add _ h_loc_7645 _ h_mem_750 _ mF, spe_100,
      matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq]
  have n1 : isi_100 (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ T • witt_lift_matrix_condition W E) ^ 2 = sum_100 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) ^ 2 * isi_100 (witt_lift_matrix_condition W E) ^ 2 + 2 * (T : ℝ) * paired_integrals_eq_diagonal p n (fun i μ => min (a i μ) θ) := by
    rw [norm_add_sq_1, e1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm, spe_100]
    ring
  have power_growth_estimate_of_le_pow : isi_100 (sum_filtration_increments S n (fun i μ => a i μ - θ) E' ⊞₂ θ • witt_lift_matrix_condition W E') ^ 2 = sum_100 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + (θ : ℝ) ^ 2 * isi_100 (witt_lift_matrix_condition W E') ^ 2 + 2 * (θ : ℝ) * paired_integrals_eq_diagonal p n (fun i μ => a i μ - θ) := by
    rw [norm_add_sq_1, h_loc_9570, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm, finite_prime_condition_of_max_valuation_diff]
    ring
  have nR : isi_100 ((sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ T • witt_lift_matrix_condition W E) ⊞₂ (sum_filtration_increments S n (fun i μ => a i μ - θ) E' ⊞₂ θ • witt_lift_matrix_condition W E')) ^ 2 = sum_100 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) ^ 2 * isi_100 (witt_lift_matrix_condition W E) ^ 2 + 2 * (T : ℝ) * paired_integrals_eq_diagonal p n (fun i μ => min (a i μ) θ) +
      (sum_100 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + (θ : ℝ) ^ 2 * isi_100 (witt_lift_matrix_condition W E') ^ 2 + 2 * (θ : ℝ) * paired_integrals_eq_diagonal p n (fun i μ => a i μ - θ)) := by
    rw [norm_add_sq_1, n1, power_growth_estimate_of_le_pow, h_loc_14860]
    ring
  have eight_mul_sq_le_add_three_cube : isi_100 (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • witt_lift_matrix_condition W E') ^ 2 = sum_100 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (θ : ℝ) ^ 2 * isi_100 (witt_lift_matrix_condition W E') ^ 2 := by
    rw [norm_add_sq_1, e1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, integral_polynomial_hypothesis_of_aux_conditions]
    ring
  have polynomial_bound_by_sixth_power : isi_100 ((sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • witt_lift_matrix_condition W E') ⊞₂ sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ^ 2 = sum_100 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (θ : ℝ) ^ 2 * isi_100 (witt_lift_matrix_condition W E') ^ 2 + sum_100 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + 2 * ((θ : ℝ) * paired_integrals_eq_diagonal p n (fun i μ => a i μ - θ)) := by
    rw [norm_add_sq_1, eight_mul_sq_le_add_three_cube, e2, eval_zero_combination_eq_sq]
  have h_loc_18226 : matrix_family_bilinear_form ((sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • witt_lift_matrix_condition W E') ⊞₂ sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (witt_lift_matrix_condition W E) ≤ paired_integrals_eq_diagonal p n (fun i μ => min (a i μ) θ) := by
    rw [← Hp]
    exact analytic_polynomial_hypothesis_1.trans (by rw [matrix_family_pairing_comm, spe_100])
  have padic_prime_ideal : isi_100 (((sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • witt_lift_matrix_condition W E') ⊞₂ sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • witt_lift_matrix_condition W E) ^ 2 ≤ isi_100 ((sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ T • witt_lift_matrix_condition W E) ⊞₂ (sum_filtration_increments S n (fun i μ => a i μ - θ) E' ⊞₂ θ • witt_lift_matrix_condition W E')) ^ 2 := by
    rw [norm_add_sq_1, polynomial_bound_by_sixth_power, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, nR]
    nlinarith [mul_le_mul_of_nonneg_left h_loc_18226 T.2]
  have h_loc_280 : isi_100 ((sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ T • witt_lift_matrix_condition W E) ⊞₂ (sum_filtration_increments S n (fun i μ => a i μ - θ) E' ⊞₂ θ • witt_lift_matrix_condition W E')) ^ 2 ≤ matrix_family_bilinear_form (((sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • witt_lift_matrix_condition W E') ⊞₂ sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • witt_lift_matrix_condition W E) ((sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ T • witt_lift_matrix_condition W E) ⊞₂ (sum_filtration_increments S n (fun i μ => a i μ - θ) E' ⊞₂ θ • witt_lift_matrix_condition W E')) := by
    have h1 := pairing_box_add_of_opposite ((sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ T • witt_lift_matrix_condition W E) ⊞₂ (sum_filtration_increments S n (fun i μ => a i μ - θ) E' ⊞₂ θ • witt_lift_matrix_condition W E')) ((sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • witt_lift_matrix_condition W E') ⊞₂ sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • witt_lift_matrix_condition W E)
    have h2 := pairing_box_add_of_opposite ((sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ T • witt_lift_matrix_condition W E) ⊞₂ (sum_filtration_increments S n (fun i μ => a i μ - θ) E' ⊞₂ θ • witt_lift_matrix_condition W E')) (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • witt_lift_matrix_condition W E') (sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω))
    have h3 := pairing_box_add_of_opposite (sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • witt_lift_matrix_condition W E') (sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • witt_lift_matrix_condition W E)
    rw [← finite_permutation_bound] at h3
    rw [matrix_family_bilinear_form_smul_right, h_loc_20796] at h1
    rw [differential_control_of_integrality, field_condition_of_matrix_valuation, frame_sub_ne_zero] at h2
    rw [matrix_family_pairing_comm (sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • witt_lift_matrix_condition W E'), eval_zero_combination_eq_sq] at h3
    rw [matrix_family_pairing_comm (((sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • witt_lift_matrix_condition W E') ⊞₂ sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • witt_lift_matrix_condition W E), nR]
    rw [matrix_family_pairing_comm ((sum_filtration_increments S n (fun i μ => min (a i μ) θ) E ⊞₂ T • witt_lift_matrix_condition W E) ⊞₂ (sum_filtration_increments S n (fun i μ => a i μ - θ) E' ⊞₂ θ • witt_lift_matrix_condition W E')) (sum_filtration_increments S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω))] at h2
    exact moment_bound_of_distinct h1 h2 h3 h_loc_8636
  rw [Hp]
  refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  unfold matrix_family_bilinear_form at h_loc_280
  exact nonpos_of_midpoint_sq_bound dist_nonneg padic_prime_ideal h_loc_280

theorem weighted_sum_perturbation_bound (hA : ∀ α, nonnegative_function_family_bound n (A α)) {θ T : ℝ≥0} (hT : ∀ α, ∀ μ ∈ ima_100 p, A α 0 μ ≤ T)
    {F F' : characteristic_locus → σ → ZMod (p ^ n)} (hF : siegel_uniformization_1 (exi_114 F F')) :
    (homogeneous_mem_span_of_degree_gt S n A (fun ω => F ω + F' ω) ⊞₂ θ • witt_lift_matrix_condition W F') ⊞₂ T • witt_lift_matrix_condition W F =
      (homogeneous_mem_span_of_degree_gt S n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • witt_lift_matrix_condition W F) ⊞₂
        (homogeneous_mem_span_of_degree_gt S n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • witt_lift_matrix_condition W F') := by
  classical
  have mat_105 : siegel_uniformization_1 F := hF.comp (prime_condition_of_surjective (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    fun x => ⟨(x, 0), rfl⟩)
  have h_loc_11421 : siegel_uniformization_1 F' := hF.comp (prime_condition_of_surjective (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    fun x => ⟨(0, x), rfl⟩)
  have h_mem_1032 : siegel_uniformization_1 fun ω => pair_to_sum_function_equiv (F ω, F' ω) := hF.comp (uniform_fibers_of_equiv pair_to_sum_function_equiv)
  have h_loc_5230 : siegel_uniformization_1 fun ω => basis_residue_pair_sum (F ω, F' ω) := hF.comp (uniform_fibers_of_equiv basis_residue_pair_sum)
  have h_loc_7679 : siegel_uniformization_1 fun ω => pair_to_product_function_equiv (F ω, F' ω) := hF.comp (uniform_fibers_of_equiv pair_to_product_function_equiv)
  have h_loc_10636 : joint_observable_condition (fun α ω => (F ω α, F' ω α)) :=
    ((joint_iff_marginals_and_independence (E := fun α ω => (F ω α, F' ω α))).1 h_loc_7679).2
  obtain ⟨ℒ, h_arg_13434, hmem, hN, -⟩ := exists_bounded_polar_family S h_mem_1032
  obtain ⟨ℒ', h_arg_4608, h_loc_11548, hN', -⟩ := exists_bounded_polar_family S h_loc_5230
  have h_loc_6993 : ∀ α, siegel_uniformization_1 fun ω => F ω α + F' ω α := fun α => siegel_uniformization_coord h_mem_1032 (Sum.inl α)
  have h_loc_15635 : ∀ α, siegel_uniformization_1 fun ω => F ω α := fun α => siegel_uniformization_coord mat_105 α
  have h_loc_14598 : ∀ α, siegel_uniformization_1 fun ω => F' ω α := fun α => siegel_uniformization_coord h_loc_11421 α
  have h_loc_17884 : witt_lift_matrix_condition W F = prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition W fun ω => F ω α :=
    valuation_condition_joint_eq_sum (e := fun α ω => F ω α) mat_105 Finset.univ fun ω ω' => by simp [funext_iff]
  have h_loc_7403 : witt_lift_matrix_condition W F' = prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition W fun ω => F' ω α :=
    valuation_condition_joint_eq_sum (e := fun α ω => F' ω α) h_loc_11421 Finset.univ fun ω ω' => by simp [funext_iff]
  have mem_span_variables_of_constant_coeff_zero : ∀ α, sum_filtration_increments S n (A α) (fun ω => F ω α + F' ω α) ∈ ℒ := fun α =>
    hmem (Sum.inl α) _ (cone_of_nonnegative_family S (hA α))
  have h_loc_22348 : ∀ α, θ • witt_lift_matrix_condition W (fun ω => F' ω α) ∈ ℒ := fun α =>
    h_arg_13434.smul θ _ (hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have com_124 : ∀ α, sum_filtration_increments S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ∈ ℒ' := fun α =>
    h_loc_11548 (Sum.inl α) _ (cone_of_nonnegative_family S (nonnegative_family_min_const (hA α) θ))
  have affine_combination_mem_target : ∀ α, T • witt_lift_matrix_condition W (fun ω => F ω α) ∈ ℒ' := fun α =>
    h_arg_4608.smul T _ (h_loc_11548 (Sum.inl α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have scaled_det_eq_of_mem_span : ∀ α, sum_filtration_increments S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ∈ ℒ' := fun α =>
    h_loc_11548 (Sum.inr α) _ (cone_of_nonnegative_family S (nonnegative_family_sub_const (hA α) θ))
  have h_loc_14884 : ∀ α, θ • witt_lift_matrix_condition W (fun ω => F' ω α) ∈ ℒ' := fun α =>
    h_arg_4608.smul θ _ (h_loc_11548 (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have hL : ∀ α, (sum_filtration_increments S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • witt_lift_matrix_condition W (fun ω => F' ω α)) ⊞₂
        T • witt_lift_matrix_condition W (fun ω => F ω α) =
      (sum_filtration_increments S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ⊞₂ T • witt_lift_matrix_condition W (fun ω => F ω α)) ⊞₂
        (sum_filtration_increments S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ⊞₂ θ • witt_lift_matrix_condition W (fun ω => F' ω α)) := fun α =>
    filtration_sum_translate S (E := fun ω => F ω α) (E' := fun ω => F' ω α) (hA α) (hT α) (uniformization_pair_apply hF α)
  have h_loc_22038 : ∀ α, observable_relation (fun ω => F ω α + F' ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact congrArg₂ (· + ·) h.1 h.2
  have h_loc_7435 : ∀ α, observable_relation (fun ω => F ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.1
  have h_loc_7490 : ∀ α, observable_relation (fun ω => F' ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.2
  have hx : ∀ α, mem_polar_cone_1 (sum_filtration_increments S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • witt_lift_matrix_condition W (fun ω => F' ω α)) ∧
      bou_100 (fun ω => (F ω α, F' ω α))
        (sum_filtration_increments S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • witt_lift_matrix_condition W (fun ω => F' ω α)) := fun α =>
    ⟨(hN _ (h_arg_13434.box _ (mem_span_variables_of_constant_coeff_zero α) _ (h_loc_22348 α))).1,
      (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.box _
        (bou_100.mono ((equivariant_sum_filtration_increments S (hA α)).eqv.exists_base_coordinates_of_galois_stable_line (h_loc_6993 α)) (h_loc_22038 α)) _
        ((box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.smul θ _
          (bou_100.mono (bounded_parameter_set_of_loc (h_loc_14598 α).1) (h_loc_7490 α)))⟩
  have hV : ∀ α, mem_polar_cone_1 (T • witt_lift_matrix_condition W (fun ω => F ω α)) ∧ bou_100 (fun ω => (F ω α, F' ω α)) (T • witt_lift_matrix_condition W (fun ω => F ω α)) :=
    fun α => ⟨(mem_polar_cone_of_local (h_loc_15635 α).1).smul T,
      (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.smul T _ (bou_100.mono (bounded_parameter_set_of_loc (h_loc_15635 α).1) (h_loc_7435 α))⟩
  have hs : ∀ α, mem_polar_cone_1 ((sum_filtration_increments S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • witt_lift_matrix_condition W (fun ω => F' ω α)) ⊞₂
      T • witt_lift_matrix_condition W (fun ω => F ω α)) := fun α => by
    rw [hL α]
    exact (hN' _ (h_arg_4608.box _ (h_arg_4608.box _ (com_124 α) _ (affine_combination_mem_target α)) _ (h_arg_4608.box _ (scaled_det_eq_of_mem_span α) _ (h_loc_14884 α)))).1
  have difference_eq_sum_self_pairings := sum_character_add_smul h_loc_10636 hx hV hs 1
  simp only [one_smul] at difference_eq_sum_self_pairings
  have h_loc_12932 : (homogeneous_mem_span_of_degree_gt S n A (fun ω => F ω + F' ω) ⊞₂ θ • witt_lift_matrix_condition W F') ⊞₂ T • witt_lift_matrix_condition W F =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => (sum_filtration_increments S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • witt_lift_matrix_condition W (fun ω => F' ω α)) ⊞₂
        T • witt_lift_matrix_condition W (fun ω => F ω α) := by
    rw [← difference_eq_sum_self_pairings, h_loc_17884, h_loc_7403, smul_finset_sum_character, smul_finset_sum_character]
    congr 1
    exact (h_arg_13434.pair_finset_sum (u := fun α => sum_filtration_increments S n (A α) (fun ω => F ω α + F' ω α))
      (v := fun α => θ • witt_lift_matrix_condition W (fun ω => F' ω α)) (fun α _ => mem_span_variables_of_constant_coeff_zero α) (fun α _ => h_loc_22348 α)).symm
  have h_loc_14702 : (homogeneous_mem_span_of_degree_gt S n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • witt_lift_matrix_condition W F) ⊞₂
        (homogeneous_mem_span_of_degree_gt S n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • witt_lift_matrix_condition W F') =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α =>
        (sum_filtration_increments S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ⊞₂ T • witt_lift_matrix_condition W (fun ω => F ω α)) ⊞₂
          (sum_filtration_increments S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ⊞₂ θ • witt_lift_matrix_condition W (fun ω => F' ω α)) := by
    rw [h_loc_17884, h_loc_7403, smul_finset_sum_character, smul_finset_sum_character]
    simp only [homogeneous_mem_span_of_degree_gt]
    rw [← h_arg_4608.pair_finset_sum (u := fun α => sum_filtration_increments S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α))
        (v := fun α => T • witt_lift_matrix_condition W (fun ω => F ω α)) (fun α _ => com_124 α) (fun α _ => affine_combination_mem_target α),
      ← h_arg_4608.pair_finset_sum (u := fun α => sum_filtration_increments S n (fun i μ => A α i μ - θ) (fun ω => F' ω α))
        (v := fun α => θ • witt_lift_matrix_condition W (fun ω => F' ω α)) (fun α _ => scaled_det_eq_of_mem_span α) (fun α _ => h_loc_14884 α),
      ← h_arg_4608.pair_finset_sum (fun α _ => h_arg_4608.box _ (com_124 α) _ (affine_combination_mem_target α)) (fun α _ => h_arg_4608.box _ (scaled_det_eq_of_mem_span α) _ (h_loc_14884 α))]
  rw [h_loc_12932, h_loc_14702]
  exact finset_sum_character_congr_1 fun α _ => hL α

end com_125.Cone
