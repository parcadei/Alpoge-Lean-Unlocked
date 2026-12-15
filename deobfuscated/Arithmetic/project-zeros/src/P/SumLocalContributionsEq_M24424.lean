module
public import P.ProjectiveResidueClass_M50558
public import P.BoundedParameterSetZero_M18810
public import P.MinReflectionLeCenter_M57608
public import P.DenMulMatrixEqOne_M29024
public import P.OneLtAndLtPrimeOfMem_M51629
public import P.ExistsExponentialCountingParameters_M58306
public import P.MeasureComplFundamentalInterval_M70446

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeIntegrals_3

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}

theorem faithful_representation_fiber : Function.Injective fun v : Fin 3 => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation v) := by
  intro i j h
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  fin_cases i <;> fin_cases j <;> simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, faithful_killing_representation] at h ⊢
  all_goals first | exact h1 (by linear_combination h) | exact h1 (by linear_combination -h)

theorem projective_residue_class_section (v : Fin 3) : projective_residue_class p (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation v)) = v := by
  have hinj := faithful_representation_fiber (p := p)
  unfold projective_residue_class
  split_ifs with h0 h1
  · exact (hinj h0).symm
  · exact (hinj h1).symm
  · fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl

theorem sum_projective_residue_class {β : Type*} [AddCommMonoid β] (f : Fin 3 → β) :
    ∑ x ∈ projective_residues_1 p, f (projective_residue_class p x) = ∑ v, f v := by
  classical
  unfold projective_residues_1
  rw [Finset.sum_image (fun a _ b _ h => faithful_representation_fiber h)]
  exact Finset.sum_congr rfl fun v _ => by rw [projective_residue_class_section]

theorem card_projective_residues : (projective_residues_1 p).card = 3 := by
  classical
  unfold projective_residues_1
  rw [Finset.card_image_of_injective _ faithful_representation_fiber]
  simp

theorem projective_residue_left_inverse {x : OnePoint (ZMod p)} (hx : x ∈ projective_residues_1 p) : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation (projective_residue_class p x)) = x := by
  classical
  unfold projective_residues_1 at hx
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
  rw [projective_residue_class_section]

def projective_matrix_point (p : ℕ) (x : OnePoint (ZMod p)) : marked_geometric_fiber :=
  open Classical in
  if x ∈ projective_residues_1 p then faithful_killing_representation (projective_residue_class p x) else Option.map (fun k : ZMod p => ((k.val : ℕ) : ℤ)) x

theorem projective_matrix_point_left_inverse (x : OnePoint (ZMod p)) : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (projective_matrix_point p x) = x := by
  classical
  unfold projective_matrix_point
  split_ifs with hx
  · exact projective_residue_left_inverse hx
  · cases x with
    | infty => rfl
    | coe k =>
      show ((((k.val : ℕ) : ℤ) : ZMod p) : OnePoint (ZMod p)) = (k : OnePoint (ZMod p))
      simp

theorem scaled_component_bound {J : Set ℝ} (blo_104 : MeasurableSet J) (t : ℝ≥0) :
    com_125.nonnegative_function_family_bound n (t • com_125.Cone.pri_103 n (J.indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun m => ?_, ⟨t, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [com_125.Cone.pri_103, Pi.smul_def]
    split_ifs
    · exact (measurable_const.indicator blo_104).const_smul t
    · simpa using measurable_const
  · simp only [Pi.smul_apply, com_125.Cone.pri_103, smul_eq_mul]
    split_ifs
    · by_cases h : μ ∈ J <;> simp [Set.indicator, h]
    · simp
  · simp only [Pi.smul_apply, com_125.Cone.pri_103, smul_eq_mul]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd (by omega) ‹¬ m < n› | simp
  · funext μ
    simp [com_125.Cone.pri_103, show ¬ m < n by omega]

theorem zero_family_bound : com_125.nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem sum_prime_profile_pairing_bound (γ : ℝ → ℝ≥0) (s t : ℝ≥0) :
    com_125.Cone.sum_100 p n (s • com_125.Cone.pri_103 n γ) (t • com_125.Cone.pri_103 n γ) =
      n * ((s : ℝ) * t * pri_101 p (com_125.mat_100 p γ) (com_125.mat_100 p γ)) := by
  unfold com_125.Cone.sum_100
  rw [Finset.sum_congr rfl (g := fun _ => (s : ℝ) * t * pri_101 p (com_125.mat_100 p γ) (com_125.mat_100 p γ)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  intro i hi
  have hi' : i < n := Finset.mem_range.1 hi
  simp only [Pi.smul_apply, com_125.Cone.pri_103, if_pos hi', pri_101, ← integral_const_mul]
  congr 1
  funext μ
  by_cases h : μ ∈ ima_100 p <;> simp [com_125.mat_100, h] <;> ring

theorem sum_reverse_fin_eq_triangular (r : ℕ) : ∑ i : Fin (r + 1), (((r - (i : ℕ) : ℕ) : ℝ)) = r * (r + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (((r - i : ℕ) : ℝ))) (r + 1), ← Nat.cast_sum]
  have h1 : ∑ j ∈ Finset.range (r + 1), (r - j) = ∑ j ∈ Finset.range (r + 1), j := by
    have := Finset.sum_range_reflect (fun j => j) (r + 1)
    simpa using this
  have h2 := Finset.sum_range_id_mul_two (r + 1)
  rw [h1]
  have h3 : ((∑ j ∈ Finset.range (r + 1), j : ℕ) : ℝ) * 2 = (r + 1) * r := by
    exact_mod_cast h2
  linarith

theorem sum_local_contributions_eq (r : ℕ) : ∑ i : Fin (r + 1), PrimeMeasureTheory.lie_representation_of_adjoint_generation r i = 0 := by
  unfold PrimeMeasureTheory.lie_representation_of_adjoint_generation
  rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
  have h2 := Finset.sum_range_id_mul_two (r + 1)
  have h3 : ((∑ j ∈ Finset.range (r + 1), j : ℕ) : ℝ) * 2 = (r + 1) * r := by
    exact_mod_cast h2
  push_cast at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

theorem lie_weight_sq_le_rank_sq (r : ℕ) (i : Fin (r + 1)) : PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ^ 2 ≤ (r : ℝ) ^ 2 := by
  unfold PrimeMeasureTheory.lie_representation_of_adjoint_generation
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have mul_vec_mem_kernel : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  nlinarith

theorem exists_weights_sum_two : (∀ v, 0 ≤ exists_bounded_projective_scaling v ∧ exists_bounded_projective_scaling v ≤ 1) ∧ ∑ v, exists_bounded_projective_scaling v = 2 := by
  refine ⟨fun v => ?_, ?_⟩
  · fin_cases v <;> simp [exists_bounded_projective_scaling, A] <;> norm_num
  · simp [exists_bounded_projective_scaling, A, Fin.sum_univ_three]; norm_num

theorem real_line_measure_univ : (rea_101 p).real Set.univ = Real.log p := by
  have h1 : (rea_101 p).real Set.univ = ((rea_101 p).map Real.log).real Set.univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply Real.measurable_log MeasurableSet.univ,
      Set.preimage_univ]
  rw [h1, PrimeMeasureBounds_6.map_log_real_line_measure, measureReal_restrict_apply_univ, Real.volume_real_Ico]
  have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  simp [max_eq_left this]

theorem integral_square_eq_prime_profile_pairing (γ : ℝ → ℝ≥0) :
    ∫ μ in ima_100 p, (γ μ : ℝ) * γ μ ∂rea_101 p = pri_101 p (com_125.mat_100 p γ) (com_125.mat_100 p γ) := by
  unfold pri_101
  rw [← integral_indicator com_125.Cone.mea_101]
  congr 1
  funext μ
  by_cases h : μ ∈ ima_100 p <;> simp [com_125.mat_100, h]

theorem projective_residue_estimate_of_prime_measure (hW : com_125.pri_102) (hp : 7 ≤ p) {norm_kronecker_eq_mul : ℝ≥0} {J : Set ℝ} (blo_104 : MeasurableSet J)
    (h_loc_8545 : J ⊆ Set.Ici (2 * (norm_kronecker_eq_mul : ℝ)) ∩ ima_100 p) {j : ℕ} (hj : j < n) :
    projective_family_weight_1 p r (projective_residues_1 p)
        (fun x => (norm_kronecker_eq_mul * (exists_bounded_projective_scaling (projective_residue_class p x)).toNNReal) • com_125.Cone.pri_103 n (J.indicator fun _ => (1 : ℝ≥0)))
        (fun _ => 0) j ≤
      (r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * norm_kronecker_eq_mul) ^ 2 *
        pri_101 p (com_125.mat_100 p (J.indicator fun _ => (1 : ℝ≥0))) (com_125.mat_100 p (J.indicator fun _ => (1 : ℝ≥0))) := by
  classical
  set γ : ℝ → ℝ≥0 := J.indicator fun _ => (1 : ℝ≥0) with hγ
  set ω : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 :=
    fun x => (norm_kronecker_eq_mul * (exists_bounded_projective_scaling (projective_residue_class p x)).toNNReal) • com_125.Cone.pri_103 n γ with h_arg_2217
  have := OrthogonalIdempotentDecomposition_1.is_finite_measure_real_line (p := p)
  have h_le_3720 : Measurable γ := measurable_const.indicator blo_104
  have h_loc_10187 : ∀ μ, (γ μ : ℝ) = if μ ∈ J then 1 else 0 := fun μ => by
    by_cases h : μ ∈ J <;> simp [hγ, h]
  have hω : ∀ v μ, (ω v j μ : ℝ) = norm_kronecker_eq_mul * exists_bounded_projective_scaling (projective_residue_class p v) * γ μ := fun v μ => by
    simp [h_arg_2217, com_125.Cone.pri_103, hj, Real.coe_toNNReal _ (exists_weights_sum_two.1 _).1]
  have hS : ∀ μ, ∑ v ∈ projective_residues_1 p, (ω v j μ : ℝ) = 2 * norm_kronecker_eq_mul * γ μ := fun μ => by
    simp_rw [hω]
    rw [sum_projective_residue_class (fun k => (norm_kronecker_eq_mul : ℝ) * exists_bounded_projective_scaling k * γ μ), ← Finset.sum_mul, ← Finset.mul_sum, exists_weights_sum_two.2]
    ring
  have hK : ∀ μ, ∑ v ∈ projective_residues_1 p, ((((fun _ => (0 : ℕ → ℝ → ℝ≥0)) v j μ : ℝ≥0) : ℝ) + r * (ω v j μ : ℝ) / 2) =
      r * norm_kronecker_eq_mul * γ μ := fun μ => by
    simp only [Pi.zero_apply, NNReal.coe_zero, zero_add]
    rw [← Finset.sum_div, ← Finset.mul_sum, hS]
    ring
  have hg : ∀ μ ∈ ima_100 p, (com_125.Cone.fin_112 (projective_residues_1 p) ω j μ : ℝ) ≤ 1 := fun μ hμ' => by
    have hμ := com_125.Cone.one_lt_and_lt_prime_of_mem hW hμ'
    have hμ0 : 0 < μ := lt_trans one_pos hμ.1
    have hsum : ∑ v ∈ projective_residues_1 p, ω v j μ / μ.toNNReal ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [← Finset.sum_div, hS, Real.coe_toNNReal _ hμ0.le, h_loc_10187]
      split_ifs with h
      · rw [div_le_one hμ0]
        have := (h_loc_8545 h).1
        simp only [Set.mem_Ici] at this
        linarith
      · simp
    have h_loc_16003 : ∀ v ∈ projective_residues_1 p, 2 * (ω v j μ / μ.toNNReal) ≤ ∑ u ∈ projective_residues_1 p, ω u j μ / μ.toNNReal := by
      intro v _
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [← Finset.sum_div, hS, hω, Real.coe_toNNReal _ hμ0.le]
      have h1 := (exists_weights_sum_two.2 ▸ exists_weights_sum_two).1 (projective_residue_class p v)
      have h_ne_zero_669 : (0 : ℝ) ≤ γ μ := NNReal.coe_nonneg _
      have hlo_200 : (0 : ℝ) ≤ norm_kronecker_eq_mul := NNReal.coe_nonneg _
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hμ0.le
      nlinarith [mul_nonneg hlo_200 h_ne_zero_669, h1.1, h1.2]
    have hd := projective_weight_sum_le_inv hp card_projective_residues hsum h_loc_16003
    unfold com_125.Cone.fin_112
    push_cast
    rw [Real.coe_toNNReal _ hμ0.le]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    calc μ * (projective_weight_sum_2 (projective_residues_1 p) fun v => ω v j μ / μ.toNNReal : ℝ) ≤ μ * (1 / p) :=
          mul_le_mul_of_nonneg_left hd hμ0.le
      _ ≤ 1 := by rw [mul_one_div, div_le_one hp0]; exact hμ.2.le
  unfold projective_family_weight_1
  have h_loc_5490 : Integrable (fun μ => (γ μ : ℝ) * γ μ) (rea_101 p |>.restrict (ima_100 p)) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun μ => ?_)
    · exact ((measurable_coe_nnreal_real.comp h_le_3720).mul (measurable_coe_nnreal_real.comp h_le_3720)).aestronglyMeasurable
    · rw [h_loc_10187]; split_ifs <;> simp
  have hint : Integrable (fun μ => ((r : ℝ) + 1) * r ^ 2 + (r + 1) * ((r : ℝ) * norm_kronecker_eq_mul) ^ 2 * ((γ μ : ℝ) * γ μ))
      (rea_101 p |>.restrict (ima_100 p)) :=
    (integrable_const _).add (h_loc_5490.const_mul _)
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun μ => Finset.sum_nonneg fun i _ => sq_nonneg _) hint
    (ae_restrict_of_forall_mem com_125.Cone.mea_101 fun μ hμ => ?_)) ?_
  · simp only
    rw [hK μ]
    have hg0 : (0 : ℝ) ≤ com_125.Cone.fin_112 (projective_residues_1 p) ω j μ := NNReal.coe_nonneg _
    have hg1 := hg μ hμ
    set g : ℝ := (com_125.Cone.fin_112 (projective_residues_1 p) ω j μ : ℝ)
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ i : Fin (r + 1), (g * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i + r * norm_kronecker_eq_mul * γ μ) ^ 2 =
        g ^ 2 * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ^ 2 + 2 * g * (r * norm_kronecker_eq_mul * γ μ) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i + (r * norm_kronecker_eq_mul * γ μ) ^ 2 := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => parabolic_lie_automorphism_exp_of_nilpotent_ad i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_local_contributions_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have rea_104 : ∑ i : Fin (r + 1), PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ^ 2 ≤ (r + 1) * r ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun i _ => lie_weight_sq_le_rank_sq r i) ?_
      simp
    have hg2 : g ^ 2 ≤ 1 := by nlinarith
    have h_le_5195 : 0 ≤ ∑ i : Fin (r + 1), PrimeMeasureTheory.lie_representation_of_adjoint_generation r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    push_cast
    nlinarith [mul_le_mul hg2 rea_104 h_le_5195 zero_le_one]
  · rw [integral_add (integrable_const _) (h_loc_5490.const_mul _),
      integral_const, integral_const_mul, integral_square_eq_prime_profile_pairing, smul_eq_mul, measureReal_restrict_apply_univ]
    have hm : (rea_101 p).real (ima_100 p) ≤ Real.log p :=
      real_line_measure_univ (p := p) ▸ measureReal_mono (Set.subset_univ _)
    have hc : (0 : ℝ) ≤ (r + 1) * r ^ 2 := by positivity
    nlinarith

end ExtendedRiemannHypothesis_1.PrimeIntegrals_3
