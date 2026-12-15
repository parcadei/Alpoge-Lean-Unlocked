import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

private theorem le_smul_step_zero {L : Type*} [CompleteValuedLattice L] (c : ℝ≥0) (x : Mri_100 L) {S : L}
    (h : S ≤ x.step 0) :
    S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [MetricCone.nnreal_zero_smul, Mri_100.zero_step]
    simp
  · rw [Mri_100.smul_step_bounds hc, zero_div]
    exact h

private theorem le_combined_step_zero {L : Type*} [CompleteValuedLattice L] (x y : Mri_100 L) {S : L} (hx : S ≤ x.step 0)
    (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  have h := Mri_100.inf_step_le_sum_step x y 0 0
  rw [add_zero] at h
  exact (le_inf hx hy).trans h

private theorem sum_index_indicator_le_one (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

private theorem generator_weight_insert {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    (r : FilteredNilpotentGenerators dep → ℝ≥0) (c : FilteredNilpotentGenerators dep) (s : Finset (FilteredNilpotentGenerators dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext q
  obtain ⟨⟨β, chart_coordinate_criterion⟩, j⟩ := q
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem representation_bound_of_monotonicity {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Finite ι] [DecidableEq ι]
    {K : BlockMatrixModel A n} {dep : ι → ℕ} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {F : 𝒜 → augmented_index_sum}
    {w : NormalizedWeightCoordinates dep → 𝒜 → A.Pol_101} (hR : RepresentationMonotonicity K F w) (hfr : ∀ P, projective_direction_relation P w) (x : FilteredNilpotentGenerators dep → A.M.F)
    (r : FilteredNilpotentGenerators dep → ℕ) (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ b, K.LieRepresentationData F w (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1) (hr : ∀ b, r b ≤ N)
    (s : Finset (FilteredNilpotentGenerators dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.LieRepresentationData F w (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => ?_⟩
    · have hw : (G.wt (n := n) dep 0 fun b =>
          if b ∈ (∅ : Finset (FilteredNilpotentGenerators dep)) then (r b : ℝ≥0) else 0) = 0 := by
        funext q
        simp [G.wt]
      rw [hw, Finset.card_empty]
      simpa using hR.zero 100 hfr
    · rw [Mri_100.zero_step]
      simp
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.LieRepresentationData F w ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c) (N * e) 100
        (N + 1) :=
      hR.mono _ _ _ _ _ _ _ _ (hR.smul _ _ _ _ _ (r c) (hx c))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr c) he) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    have h₂ := hR.box _ _ _ _ _ _ 100 _ _ h₁ hy hle
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [generator_weight_insert (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine hR.mono _ _ _ _ _ _ _ _ h₂ (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact le_combined_step_zero _ _ (le_smul_step_zero _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem sum_weight_rounding_error_bound {ι : Type} {dep : ι → ℕ} {n : ℕ} (N : ℕ)
    (t : FilteredNilpotentGenerators dep → ℝ≥0) (α : NormalizedWeightCoordinates dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  classical
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_index_indicator_le_one n (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension α.1))
  obtain ⟨β, chart_coordinate_criterion⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs with hj hb
  · have h₀ : 0 ≤ (N : ℝ) * t β := by positivity
    have h₁ := Nat.floor_le h₀
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · simp
  · simp

theorem core_descent_holds_1 : core_descent := by
  intro base_condition_15 finite_family_eq measure_independence_eq finite_family_eq_1 finite_type_eq real_identity A n ι _ _ K dep τ a hN hS V t ht
  have h_loc_8440 := finite_family_eq K dep τ hN hS
  have hR : RepresentationMonotonicity K a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) := measure_independence_eq K hN a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep))
  have hw : ∀ P, projective_direction_relation P (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) := ((finite_family_eq_1 K).1 (NormalizedWeightCoordinates dep)).frame
  have h_loc_4948 : Fintype.card (NormalizedWeightCoordinates dep) ≤ K.Q ^ 15 := h_loc_8440.card.2.2
  have h_le_1300 : Fintype.card (FilteredNilpotentGenerators dep) ≤ K.Q ^ 15 := by
    have h := h_loc_4948
    rw [Fintype.card_prod, Fintype.card_bool] at h
    omega
  set N : ℕ := K.Q ^ 20 with h_loc_22791
  have hN1 : 1 ≤ N := hN.one_le_q_pow 20
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast hN1
  have h_le_5814 : N + 2 ≤ K.Q ^ 21 := by
    have h₁ := hN.mul_pow_le_geometric_moment (i := 20) (j := 21) (by norm_num)
    omega
  have h_le_5254 : (Fintype.card (FilteredNilpotentGenerators dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have h₁ : Fintype.card (FilteredNilpotentGenerators dep) + 1 ≤ K.Q ^ 16 := by
      have := hN.mul_pow_le_geometric_moment (i := 15) (j := 16) (by norm_num)
      have := hN.one_le_q_pow 15
      omega
    calc (Fintype.card (FilteredNilpotentGenerators dep) + 1) * (N + 2) ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul h₁ h_le_5814
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by have := hN.hundred_le_Q; omega) (by norm_num)
  have h_le_6738 : Fintype.card (FilteredNilpotentGenerators dep) * (N + 2) ≤ K.Q ^ 60 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      (h_le_5254.trans (Nat.pow_le_pow_right (by have := hN.hundred_le_Q; omega) (by norm_num)))
  let r : FilteredNilpotentGenerators dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b => by
    have h : ((r b : ℕ) : ℝ) ≤ N :=
      (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_right h_le_1119.le (by exact_mod_cast ht b))
    exact_mod_cast h
  have hx : ∀ b, K.LieRepresentationData a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (G.wt dep 0 (Pi.single b 1)) (V.x 0 (Pi.single b 1))
      (K.eval_append_rename_right 60) 100 1 := fun b =>
    (V.rep 0 (Pi.single b 1) fun β => ⟨by simp, by by_cases h : β = b <;> simp [h]⟩).2.1
  obtain ⟨y, hy, exists_square_parameter_configuration⟩ := representation_bound_of_monotonicity hR hw (fun b => V.x 0 (Pi.single b 1)) r N
    (K.eval_append_rename_right 60) (hN.scale_function_pos 60).le hx hr Finset.univ (by rw [Finset.card_univ]; exact h_le_6738)
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS' => ?_⟩
  ·
    have hxt : K.LieRepresentationData a.F (K.exists_complementary_rank_minor (NormalizedWeightCoordinates dep)) (G.wt dep 0 t) (V.x 0 t) (K.eval_append_rename_right 60) 100 1 :=
      (V.rep 0 t fun β => ⟨by simp, ht β⟩).2.1
    have h_le_3333 := hR.smul _ _ _ _ _ N hxt
    have pro_100 : K.S.Inv_100 a.F ((10 : ℕ) * K.π) :=
      ((finite_type_eq K hN).2 a.F a.irreducibility_scalar a.finite_index_condition_3 h_loc_4948).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hd := (real_identity K hN a.F _ _ _ _ _ _ _ _ _ _ _ pro_100 h_le_3333 hy (by norm_num) (by norm_num)
      (by rw [Finset.card_univ]; nlinarith)).1
    have hdist := (abs_sub_le_iff.1 hd).1
    have hgd := (base_condition_15 K.S ((N : ℝ≥0) • G.wt dep 0 t)
      (G.wt dep 0 fun b => if b ∈ Finset.univ then (r b : ℝ≥0) else 0)).1
    simp only [Finset.mem_univ, ite_true] at hgd
    have hsum : ∑ α : NormalizedWeightCoordinates dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ K.Q ^ 15 := by
      refine le_trans (Finset.sum_le_sum fun α _ =>
        pow_le_one₀ (Finset.sum_nonneg fun j _ => abs_nonneg _)
        (sum_weight_rounding_error_bound N t α)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast h_loc_4948
    set u := K.eval_append_rename_right 10 with hu
    have hu1 : 1 ≤ u := hN.one_le_eval_append_rename_right_of_le_sixty (by norm_num)
    have homogeneous_pred : K.lam = (K.Q : ℝ) ^ 10 * u := by
      rw [hN.scale_pow_mul_shift (a := 10) (i := 0) (j := 10) rfl, BlockMatrixModel.ScaleSeparationBounds_1.eval_zero_1]
    have h_loc_7396 : g_of_lefschetz_and_symmetric_operators K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      have hM : 0 ≤ (K.Q : ℝ) ^ 18 * u := by positivity
      have hsq : g_of_lefschetz_and_symmetric_operators K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ^ 2 ≤
          ((K.Q : ℝ) ^ 18 * u) ^ 2 := by
        refine hgd.trans ?_
        have hk := hN.mul_kappa_le
        have h₁ : (n : ℝ) * K.S.κ * ∑ α : NormalizedWeightCoordinates dep,
            (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
            (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤
            2 / 5 * K.Q * K.lam ^ 2 * (K.Q : ℝ) ^ 15 :=
          mul_le_mul hk hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        refine h₁.trans ?_
        rw [homogeneous_pred]
        have hQ := hN.re_quadratic_form_pos
        have : 2 / 5 * (K.Q : ℝ) * ((K.Q : ℝ) ^ 10 * u) ^ 2 * (K.Q : ℝ) ^ 15 =
            2 / 5 * ((K.Q : ℝ) ^ 36 * u ^ 2) := by ring
        rw [this]
        have : ((K.Q : ℝ) ^ 18 * u) ^ 2 = (K.Q : ℝ) ^ 36 * u ^ 2 := by ring
        rw [this]
        have : 0 ≤ (K.Q : ℝ) ^ 36 * u ^ 2 := by positivity
        linarith
      exact (le_abs_self _).trans ((sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hM))
    have h_loc_19427 : (N : ℝ) * K.eval_append_rename_right 60 = K.eval_append_rename_right 40 := by
      rw [h_loc_22791, Nat.cast_pow]
      exact hN.scale_pow_mul_shift (a := 20) rfl
    have h_loc_6274 : (K.Q : ℝ) ^ 15 * K.eval_append_rename_right 40 = K.eval_append_rename_right 25 := hN.scale_pow_mul_shift (a := 15) rfl
    have h_loc_14222 : (Fintype.card (FilteredNilpotentGenerators dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast h_le_1300
    have hE : ((Finset.univ : Finset (FilteredNilpotentGenerators dep)).card : ℝ) * (N * K.eval_append_rename_right 60 + 1) ≤
        K.eval_append_rename_right 25 + (K.Q : ℝ) ^ 15 := by
      rw [Finset.card_univ, h_loc_19427, ← h_loc_6274]
      have := mul_le_mul_of_nonneg_right h_loc_14222 (by linarith [hN.scale_function_pos 40] : (0 : ℝ) ≤ K.eval_append_rename_right 40 + 1)
      linarith
    have hlo_139 : K.eval_append_rename_right 40 ≤ u := hN.weighted_valuation_bound (by norm_num)
    have h_loc_10886 : K.eval_append_rename_right 25 ≤ u := hN.weighted_valuation_bound (by norm_num)
    have h_le_5362 : 1 ≤ (K.Q : ℝ) ^ 15 := hN.one_le_relation_prime_pow 15
    have hA : 100 * ((K.Q : ℝ) ^ 18 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.mul_pow_le_of_mul_le (i := 18) (j := 20) (by norm_num)
      nlinarith
    have hB : 100 * ((K.Q : ℝ) ^ 15 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.mul_pow_le_of_mul_le (i := 15) (j := 20) (by norm_num)
      nlinarith
    have hC : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_right (by linarith) hu1
    have h_le_3096 : dist ((N : ℝ≥0) • V.x 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      have hD : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) h_le_5362
      have h_le_5361 : dist ((N : ℝ≥0) • V.x 0 t) y ≤
          g_of_lefschetz_and_symmetric_operators K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) +
          ((N : ℝ) * K.eval_append_rename_right 60 + ((Finset.univ : Finset (FilteredNilpotentGenerators dep)).card : ℝ) * (N * K.eval_append_rename_right 60 + 1) +
            1) := by
        simp only [Finset.mem_univ, ite_true] at hdist
        linarith
      rw [h_loc_19427] at h_le_5361
      rw [h_loc_19427] at hE
      linarith
    have hx0 : V.x 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.x 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega) : (N : ℝ≥0) ≠ 0), one_smul]
    rw [hx0, MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ h_le_1119]
    have h_loc_19003 : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [h_loc_22791, Nat.cast_pow]
    rw [h_loc_19003]
    exact h_le_3096
  ·
    refine le_smul_step_zero _ _ (exists_square_parameter_configuration S fun b _ => ?_)
    have h := hS' b
    have com_102 : V.val ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.x 0 (Pi.single b 1)).step (V.norm_kronecker_eq_mul 0 (Pi.single b 1) 0) := by
      change A.exists_bounded_metric_extension (a.mv 0) _ = _
      rw [a.eventually_bounded_scaled_displacement]
      exact A.arithmeticAction_1.one Unit _
    rw [com_102] at h
    have hl : (0 : ℝ) ≤ (V.norm_kronecker_eq_mul 0 (Pi.single b 1) 0 : ℝ) := by
      have := (V.exists_group_factorization 0 (Pi.single b 1) 0).1
      simpa using this
    exact h.trans ((V.x 0 (Pi.single b 1)).anti hl)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
