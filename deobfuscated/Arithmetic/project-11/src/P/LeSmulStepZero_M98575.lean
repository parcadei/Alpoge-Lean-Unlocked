import P.UltrascaleBounds_M74046
import P.LargeParameterBoundAdd_M40161
import P.LogQuadraticBound_M82282

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

private theorem le_smul_step_zero {L : Type*} [CompleteValuedLattice L] (c : ℝ≥0) (x : Mri_100 L) {S : L}
    (h : S ≤ x.step 0) : S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [MetricCone.nnreal_zero_smul, Mri_100.zero_step]
  · rwa [Mri_100.smul_step_bounds hc, zero_div]

private theorem le_combined_step_zero {L : Type*} [CompleteValuedLattice L] (x y : Mri_100 L) {S : L}
    (hx : S ≤ x.step 0) (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  simpa using (le_inf hx hy).trans (Mri_100.inf_step_le_sum_step x y 0 0)

private theorem sum_index_indicator_le_one (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type}

private theorem generator_weight_insert [DecidableEq ι] {dep : ι → ℕ} (r : FilteredNilpotentGenerators dep → ℝ≥0) (c : FilteredNilpotentGenerators dep)
    (s : Finset (FilteredNilpotentGenerators dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext ⟨⟨β, chart_coordinate_criterion⟩, j⟩
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem weighted_residue_estimate [DecidableEq ι] {K : LevelParameters d n}
    {dep : ι → ℕ} [Fintype (FilteredNilpotentGenerators dep)] (h : K.LargeParameterBounds) (Z : NormalizedWeightCoordinates dep → residue_measure) (x : FilteredNilpotentGenerators dep →
        A.M.F)
    (r : FilteredNilpotentGenerators dep → ℕ) (N : ℕ) {e : ℝ} (he : 0 ≤ e)
    (hx : ∀ b, K.weighted_residue_condition_1 Z (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1)
    (hr : ∀ b, r b ≤ N) (s : Finset (FilteredNilpotentGenerators dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.weighted_residue_condition_1 Z (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => by simp [Mri_100.zero_step]⟩
    have hw : (G.wt (n := n) dep 0 fun _ => (0 : ℝ≥0)) = 0 := by
      funext q
      simp [G.wt]
    simpa [hw] using LevelParameters.weighted_residue_zero h Z 100
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.weighted_residue_condition_1 Z ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c)
        (N * e) 100 (N + 1) :=
      ((hx c).local_data_add_nsmul h (r c)).mono h (by gcongr; exact_mod_cast hr c) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [generator_weight_insert (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine (h₁.large_parameter_bound_add h hy hle).mono h (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact le_combined_step_zero _ _ (le_smul_step_zero _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem sum_weight_rounding_error_bound {dep : ι → ℕ} (N : ℕ) (t : FilteredNilpotentGenerators dep → ℝ≥0)
    (α : NormalizedWeightCoordinates dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  refine (Finset.sum_le_sum fun j _ => ?_).trans (sum_index_indicator_le_one n (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension α.1))
  obtain ⟨β, chart_coordinate_criterion⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs
  · have h₁ := Nat.floor_le (by positivity : (0 : ℝ) ≤ N * t β)
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  all_goals simp

namespace PrimeTestData.WeightedLevelRepresentation
variable [Fintype ι] [DecidableEq ι] {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : PrimeTestData K dep τ} (V : a.WeightedLevelRepresentation)

theorem step_zero_of_residue_bounds (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (t : FilteredNilpotentGenerators dep → ℝ≥0)
    (ht : ∀ β, t β ≤ 1) :
    ∃ x' : A.M.F, dist (V.rep 0 t) x' ≤ K.number_field_rank_parameter 10 ∧
      ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.weighted_residue_subobject ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0 := by
  have hQ := h.hundred_le_Q
  have h_loc_4948 : Fintype.card (NormalizedWeightCoordinates dep) ≤ K.Q ^ 15 := (coordinate_card_bounds h hs).2.2
  have h_le_1300 : Fintype.card (FilteredNilpotentGenerators dep) ≤ K.Q ^ 15 := by
    rw [Fintype.card_prod, Fintype.card_bool] at h_loc_4948
    omega
  set N : ℕ := K.Q ^ 20 with hN
  have hN1 : 1 ≤ N := h.one_le_scale_pow 20
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hc : (Fintype.card (FilteredNilpotentGenerators dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have h_lt_382 := h.hundred_mul_pow_le_pow_1 (i := 15) (j := 16) (by norm_num)
    have h21 := h.hundred_mul_pow_le_pow_1 (i := 20) (j := 21) (by norm_num)
    have h_lt_190 := h.one_le_scale_pow 15
    calc _ ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul (by omega) (by omega)
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_6738 : (Finset.univ : Finset (FilteredNilpotentGenerators dep)).card * (N + 2) ≤ K.Q ^ 60 := by
    have := Nat.pow_le_pow_right (n := K.Q) (by omega) (show 59 ≤ 60 by norm_num)
    rw [Finset.card_univ]
    nlinarith
  let r : FilteredNilpotentGenerators dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b =>
    Nat.floor_le_of_le (mul_le_of_le_one_right h_le_1119.le (by exact_mod_cast ht b))
  have hx : ∀ b, K.weighted_residue_condition_1 a.frame (G.wt dep 0 (Pi.single b 1)) (V.rep 0 (Pi.single b 1))
      (K.number_field_rank_parameter 60) 100 1 := fun b =>
    (V.rep_spec 0 _ fun β => ⟨by simp, by rw [Pi.single_apply]; split_ifs <;> simp⟩).2.1
  obtain ⟨y, hy, exists_square_parameter_configuration⟩ := weighted_residue_estimate h a.frame
    (fun b => V.rep 0 (Pi.single b 1)) r N (h.log_scale_pos 60).le hx hr Finset.univ h_le_6738
  simp only [Finset.mem_univ, ite_true, Finset.card_univ] at hy
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS => le_smul_step_zero _ _ (exists_square_parameter_configuration S fun b _ => ?_)⟩
  ·
    have h_le_3333 := (V.rep_spec 0 t fun β => ⟨by simp, ht β⟩).2.1.local_data_add_nsmul h N
    have pro_100 :=
      (LevelParameters.smooth_homogeneous_pair (Z' := a.frame) h 1 a.finite_index_condition_3 (fun α => (a.size α).2) h_loc_4948).2.1
    have hd := (abs_sub_le_iff.1 (h_le_3333.large_parameter_comparison h pro_100 hy (by norm_num) (by norm_num)
      (by nlinarith)).1).1
    set u := K.number_field_rank_parameter 10
    have homogeneous_pred : K.prime_sum_constant = (K.Q : ℝ) ^ 10 * u := by
      rw [h.pow_mul_log_bound_shift (a := 10) (i := 0) rfl, LevelParameters.log_bound_zero]
    have hsum : ∑ α : NormalizedWeightCoordinates dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => (r b : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ (K.Q : ℝ) ^ 15 := by
      refine (Finset.sum_le_sum fun α _ => pow_le_one₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (sum_weight_rounding_error_bound N t α)).trans ?_
      simpa using (show (Fintype.card (NormalizedWeightCoordinates dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 by exact_mod_cast h_loc_4948)
    have hgd : meromorphic_valuation_condition_2.prime_cutoff_pairing K.level ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0
        fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      refine (abs_le_of_sq_le_sq' ((meromorphic_valuation_condition_2.valuation_norm_condition_holds.2.2.2.2.2.2.1 K.level _
          _).trans ?_)
        (mul_pos (h.q_pow_pos 18) (h.log_scale_pos 10)).le).2
      refine (mul_le_mul h.level_parameter_bound_1 hsum (by positivity) (by positivity)).trans ?_
      rw [homogeneous_pred]
      nlinarith [h.q_pow_pos 36, sq_nonneg u]
    have hlo_139 : (N : ℝ) * K.number_field_rank_parameter 60 = K.number_field_rank_parameter 40 := by
      rw [hN, Nat.cast_pow]
      exact h.pow_mul_log_bound_shift rfl
    have h_loc_10886 : (K.Q : ℝ) ^ 15 * K.number_field_rank_parameter 40 = K.number_field_rank_parameter 25 := h.pow_mul_log_bound_shift rfl
    have hcard : (Fintype.card (FilteredNilpotentGenerators dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast h_le_1300
    have h_le_4969 : K.number_field_rank_parameter 40 ≤ u := h.log_scale_antitone (by norm_num)
    have h_le_2084 : K.number_field_rank_parameter 25 ≤ u := h.log_scale_antitone (by norm_num)
    have hu1 : 1 ≤ u := h.one_le_number_field_log_bound_of_le_sixty (by norm_num)
    have h_le_5742 := mul_le_mul_of_nonneg_right
      (h.hundred_mul_pow_le_pow (i := 18) (j := 20) (by norm_num)) (by linarith : 0 ≤ u)
    have h_lt_190 := mul_le_mul_of_nonneg_right
      (h.hundred_mul_pow_le_pow (i := 15) (j := 20) (by norm_num)) (by linarith : 0 ≤ u)
    have h_loc_1906 : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u :=
      le_mul_of_one_le_right (h.q_pow_pos 15).le hu1
    have h_le_7205 : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) (h.one_le_scale_pow_1 15)
    have h_loc_11165 := mul_le_mul_of_nonneg_right hcard
      (by linarith [h.log_scale_pos 40] : (0 : ℝ) ≤ K.number_field_rank_parameter 40 + 1)
    have h_loc_1709 : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [hN, Nat.cast_pow]
    have hdist : dist ((N : ℝ≥0) • V.rep 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      rw [hlo_139] at hd
      linarith
    have hx0 : V.rep 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.rep 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [hx0, MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ h_le_1119, h_loc_1709]
    exact hdist
  ·
    have com_102 : V.weighted_residue_subobject ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.rep 0 (Pi.single b 1)).step (V.level 0 (Pi.single b 1) 0) := by
      change (A.act.hom (a.move 0)).app Unit _ = _
      rw [a.move_base_configuration]
      exact A.act.one Unit _
    have hl : (0 : ℝ) ≤ V.level 0 (Pi.single b 1) 0 := by
      simpa using (V.level_bounds 0 (Pi.single b 1) 0).1
    exact (com_102 ▸ hS b).trans ((V.rep 0 (Pi.single b 1)).anti hl)

end PrimeTestData.WeightedLevelRepresentation

end ExplicitBounds_1.RationalUltrascale
