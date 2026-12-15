module

public import P.RealPlaceFactorSize_M71925
public import P.FrameMatrixMulApplyMono_M88880
public import P.JointUniformizationOption_M04606
public import P.EntropyLeLogCardOfLoc_M03106
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.EventuallyNormSubFderivLeSecondVariabl_M49789

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.ResidueIntegration_4
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D)
  {n : ℕ} {T pair_indexed_matrix lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

omit [W.IsDense] in
theorem bounded_parameter_mono {Γ Δ : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : observable_relation Z Z') {y : W.M.F} (hy : bou_100 Z y) :
    bou_100 Z' y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem observable_relation_trans {Γ Δ Θ : Type} {A : characteristic_locus → Γ} {B : characteristic_locus → Δ} {C : characteristic_locus → Θ} (h : observable_relation A B)
    (h' : observable_relation B C) : observable_relation A C :=
  fun ω ω' hω => h ω ω' (h' ω ω' hω)

def masked_observable_pair {G Θ : Type} [Zero G] (e : characteristic_locus → σ₁ → G) (Z₁ : characteristic_locus → Θ) (c : σ₁) : characteristic_locus → (σ₁ → G) × Θ :=
  fun ω => ((fun b' => if b' = c then 0 else e ω b'), Z₁ ω)

theorem indep_masked_observable_pair {G Θ : Type} [Fintype G] [Zero G] [Fintype Θ] {e : characteristic_locus → σ₁ → G} {Z₁ : characteristic_locus → Θ}
    (h : siegel_uniformization_1 (exi_114 e Z₁)) (c : σ₁) : Indep (fun ω => e ω c) (masked_observable_pair e Z₁ c) := by
  classical
  let f : (σ₁ → G) × Θ → G × (({b' // b' ≠ c} → G) × Θ) := fun x => (x.1 c, (fun b => x.1 b, x.2))
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨g, θ⟩ ⟨g', θ'⟩ hgg
      simp only [f, Prod.mk.injEq] at hgg
      obtain ⟨h1, h2, h3⟩ := hgg
      refine Prod.ext (funext fun b => ?_) h3
      by_cases hb : b = c
      · subst hb; exact h1
      · exact congrFun h2 ⟨b, hb⟩
    · rintro ⟨a, g, θ⟩
      refine ⟨(fun b => if hb : b = c then a else g ⟨b, hb⟩, θ), ?_⟩
      refine Prod.ext (by simp [f]) (Prod.ext (funext fun b => by simp [f, b.2]) rfl)
  have hu : siegel_uniformization_1 (exi_114 (fun ω => e ω c) (fun ω => ((fun b : {b' // b' ≠ c} => e ω b), Z₁ ω))) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h (Equiv.ofBijective f hf)
  have hi := (uniform_pair_iff.1 hu).2.2
  refine Indep.mono hi (FiniteMeasureModels.random_variable_relation_refl _) ?_
  intro ω ω' hω
  simp only [Prod.mk.injEq] at hω
  obtain ⟨h1, h2⟩ := hω
  simp only [masked_observable_pair, Prod.mk.injEq]
  refine ⟨funext fun b' => ?_, h2⟩
  by_cases hb : b' = c
  · simp [hb]
  · simp only [hb, ite_false]; exact congrFun h1 ⟨b', hb⟩

omit [Fintype σ₁] in
theorem masked_pair_trace_relation {G Θ : Type} [Zero G] (e : characteristic_locus → σ₁ → G) (Z₁ : characteristic_locus → Θ) (c : σ₁) :
    observable_relation (exi_114 (fun ω => e ω c) (masked_observable_pair e Z₁ c)) (exi_114 e Z₁) ∧
      observable_relation (exi_114 e Z₁) (exi_114 (fun ω => e ω c) (masked_observable_pair e Z₁ c)) := by
  classical
  constructor
  · intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    show (e ω c, masked_observable_pair e Z₁ c ω) = (e ω' c, masked_observable_pair e Z₁ c ω')
    simp only [masked_observable_pair, hω.1, hω.2]
  · intro ω ω' hω
    simp only [masked_observable_pair, Prod.mk.injEq] at hω
    obtain ⟨h1, h2, h3⟩ := hω
    simp only [Prod.mk.injEq, h3, and_true]
    funext b'
    by_cases hb : b' = c
    · subst hb; exact h1
    · have := congrFun h2 b'; simpa [hb] using this

open Classical in
theorem supported_prime_family_bound (hW : pri_102) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, nonnegative_function_family_bound n (b α)) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (h_loc_20540 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card) (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ pair_indexed_matrix)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_loc_6168 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [Fintype h_arg_10458] (X : characteristic_locus → ZMod M) (T₀ : characteristic_locus → h_arg_11094) (T₁ : characteristic_locus → h_arg_10458)
    (h_loc_732 : siegel_uniformization_1 fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (h_mem_2028 : (Fintype.card h_arg_11094 : ℝ) ≤ Real.exp T) (h_loc_22292 : (Fintype.card h_arg_10458 : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → characteristic_locus → ℤ) (hV : V none = exists_uniform_adjoint_residual_bound X)
    (h_ne_zero_1096 : ∀ a, Loc (V (some (.inl a))) ∧ observable_relation (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ observable_relation (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod (p ^ n)) (hE : prime_power_residue_condition_1 τ E V) :
    ∃ (E' : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod (p ^ n)) (Δ : Type) (Z : characteristic_locus → Δ), (siegel_uniformization_1 fun ω α => E' α ω) ∧
      Indep (E' (some (.inr j))) Z ∧
      (∀ b' : σ₁, b' ≠ j → ∃ (Δ' : Type) (Z' : characteristic_locus → Δ'), Indep (E' (some (.inr b'))) Z' ∧
        observable_relation (exi_114 (E' (some (.inr b'))) Z') (exi_114 (E' (some (.inr j))) Z) ∧
        observable_relation (exi_114 (E' (some (.inr j))) Z) (exi_114 (E' (some (.inr b'))) Z')) ∧
      isi_100 (Cone.projective_scalar_extension N (projective_weighted_value (residue_pair_measure_1 S n b E none (some (.inr j))))) ^ 2 ≤
        isi_100 (Cone.projective_scalar_extension N (projective_weighted_value (residue_pair_measure_1 S n b E' none (some (.inr j))))) ^ 2 +
          10 ^ 3 * pair_indexed_matrix ^ 2 * T ^ 4 * (1 + N.card ^ 2 * exists_uniform_approximation_exponent (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) ∧
      isi_100 (Cone.projective_scalar_extension (insert OnePoint.infty N) (Function.update (projective_weighted_value (residue_pair_measure_1 S n b E' none (some (.inr j))))
              OnePoint.infty (hi.toNNReal • witt_lift_matrix_condition W (exi_114 (E' (some (.inr j))) Z)))) ^ 2 -
              10 ^ 3 * pair_indexed_matrix ^ 2 * T ^ 4 * (1 + N.card ^ 2 * exists_uniform_approximation_exponent (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) ≤
        isi_100 (Cone.projective_scalar_extension (insert OnePoint.infty N) (Function.update (projective_weighted_value (residue_pair_measure_1 S n b E none (some (.inr j))))
          OnePoint.infty (hi.toNNReal • witt_lift_matrix_condition W T₁))) ^ 2 := by
  classical
  have h_le_3142 : 0 ≤ pair_indexed_matrix := by linarith
  set φ := exists_uniform_approximation_exponent (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) with h_loc_3056
  have hφ : 0 ≤ φ := Real.sqrt_nonneg _
  clear_value φ
  have h_loc_1740 : thi_100 (fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (fun ω => (0 : ℤ) * V (some (.inr j)) ω)) ω ≠
      exists_uniform_adjoint_residual_bound X ω + (0 : ℤ) * V (some (.inr j)) ω) ≤ τ := by
    rw [FiniteMeasureModels.measure_eq_zero_of_forall_not]
    · exact hτ
    · intro ω
      simp only [ne_eq, zero_mul, add_zero, not_not]
      unfold valuation_of_directional_difference exists_uniform_adjoint_residual_bound
      simp
  obtain ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, h_loc_7275, h_loc_6295, h_loc_129, h_loc_13516, h_loc_20222, hf1, h_le_807, -, -⟩ :=
    joint_uniformization_option j X T₀ T₁ h_loc_732 V hV h_ne_zero_1096 hV₁ E hE 0 h_loc_1740
  set e : characteristic_locus → σ₁ → ZMod (p ^ n) := fun ω b' => E'' (some (.inr b')) ω with he
  have hC : siegel_uniformization_1 (exi_114 e Z₁) := FiniteMeasureModels.uniformization_right (FiniteMeasureModels.uniformization_right h_loc_13516)
  set complex_valuation_condition : characteristic_locus → (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) × ZMod M × h_arg_11094 × h_arg_10458 :=
    fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω) with h_loc_6922
  have h_loc_3733 : siegel_uniformization_1 R₁ := FiniteMeasureModels.uniformization_right (FiniteMeasureModels.uniformization_right h_loc_7275)
  have h_loc_12795 : observable_relation R₁ (fun ω => (R₂ ω, R₀ ω, R₁ ω)) := by
    intro ω ω' h; simp only [Prod.mk.injEq] at h; exact h.2.2
  have h_loc_3065 : observable_relation T₁ complex_valuation_condition := by
    intro ω ω' h; simp only [h_loc_6922, Prod.mk.injEq] at h; exact h.2.2.2
  have h_le_3826 : Indep complex_valuation_condition R₁ := Indep.mono h_loc_6295 (FiniteMeasureModels.random_variable_relation_refl _) h_loc_12795
  have hTR : Indep T₁ R₁ := Indep.mono h_loc_6295 h_loc_3065 h_loc_12795
  have h_loc_19127 : Loc T₁ := Loc.smooth_curve_pair_function h_le_3826.1 h_loc_3065
  have hfix : ∀ v ∈ N, bou_100 complex_valuation_condition (projective_weighted_value (residue_pair_measure_1 S n b E none (some (.inr j))) v) := by
    intro v wed_100
    induction v using OnePoint.rec with
    | infty => exact absurd wed_100 h_loc_20540
    | coe v0 =>
      show bou_100 complex_valuation_condition (residue_pair_measure_1 S n b E none (some (.inr j)) (v0.val : ℤ))
      have hu := siegel_uniformization_row_add (i := (none : Option (σ₀ ⊕ σ₁))) (j := some (.inr j)) (by simp) hE.1
        (((v0.val : ℤ) : ZMod (p ^ n)))
      refine bounded_parameter_mono ?_ (Cone.bounded_parameter_of_uniform S hb hu)
      intro ω ω' h
      simp only [h_loc_6922, Prod.mk.injEq] at h
      funext α
      simp only [row_transvection, Function.update_apply]
      split_ifs with hα
      · show E none ω + _ * E (some (.inr j)) ω = E none ω' + _ * E (some (.inr j)) ω'
        rw [congrFun h.1 none, congrFun h.1 (some (.inr j))]
      · exact congrFun h.1 α
  have h_loc_17884 : witt_lift_matrix_condition W (exi_114 (E'' (some (.inr j))) (masked_observable_pair e Z₁ j)) = witt_lift_matrix_condition W (exi_114 T₁ R₁) :=
    valuation_matrix_eq_of_same_fibers (observable_relation_trans (masked_pair_trace_relation e Z₁ j).1 hf1) (observable_relation_trans h_le_807 (masked_pair_trace_relation e Z₁ j).2)
  have form_nonneg_of_mem : 0 ≤ (n : ℝ) * Real.log p := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have h_le_5321 : (Fintype.card σ₁ : ℝ) ≤ T := by
    refine le_trans ?_ hcard
    exact_mod_cast Fintype.card_le_of_injective (fun b' => some (Sum.inr b'))
      (fun x y h => by simpa using h)
  have h_le_7296 : Real.log (Fintype.card (σ₁ → ZMod (p ^ n))) ≤ T ^ 2 := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    have : (Fintype.card σ₁ : ℝ) * (n * Real.log p) ≤ T * T :=
      mul_le_mul h_le_5321 hn form_nonneg_of_mem (by linarith)
    nlinarith
  have h_mem_2352 : H R₁ ≤ T ^ 2 := (entropy_le_log_card_of_loc h_loc_3733.1).trans h_le_7296
  have h_le_8087 : H (exi_114 T₁ R₁) ≤ 2 * T ^ 2 := by
    have h1 := entropy_le_log_card_of_loc (Loc.exi_114 h_loc_19127 h_loc_3733.1)
    have : Nonempty h_arg_10458 := ⟨T₁ (Classical.arbitrary characteristic_locus)⟩
    have hpos : (0 : ℝ) < Fintype.card h_arg_10458 := by exact_mod_cast Fintype.card_pos
    have h_lt_1150 : (0 : ℝ) < Fintype.card (σ₁ → ZMod (p ^ n)) := by exact_mod_cast Fintype.card_pos
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul hpos.ne' h_lt_1150.ne'] at h1
    have h2 : Real.log (Fintype.card h_arg_10458) ≤ T := by
      calc Real.log (Fintype.card h_arg_10458) ≤ Real.log (Real.exp T) := Real.log_le_log hpos h_loc_22292
        _ = T := Real.log_exp T
    nlinarith
  have hu : isi_100 (hi.toNNReal • witt_lift_matrix_condition W (exi_114 T₁ R₁)) ≤ 2 * pair_indexed_matrix * T := by
    rw [gauss_valuation_smul]
    have hF : isi_100 (witt_lift_matrix_condition W (exi_114 T₁ R₁)) ≤ 2 * T := by
      have h1 := local_value_sq_eq (W := W) (Loc.exi_114 h_loc_19127 h_loc_3733.1)
      have h0 : 0 ≤ isi_100 (witt_lift_matrix_condition W (exi_114 T₁ R₁)) := dist_nonneg
      nlinarith
    have hhi : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
    rw [hhi]
    have h0 : 0 ≤ isi_100 (witt_lift_matrix_condition W (exi_114 T₁ R₁)) := dist_nonneg
    nlinarith
  have matrix_comparison_of_local_data : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have polynomial_relation_iff : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have h_loc_20991 : ∀ (s : ZMod (p ^ n)) α, thi_100 (fun ω => row_transvection E'' none (some (.inr j)) s α ω ≠
      row_transvection E none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ := by
    intro s α; simpa [ne_comm] using h_loc_20222 s α
  refine ⟨E'', _, masked_observable_pair e Z₁ j, h_loc_129, indep_masked_observable_pair hC j,
    fun b' _ => ⟨_, masked_observable_pair e Z₁ b', indep_masked_observable_pair hC b',
      observable_relation_trans (masked_pair_trace_relation e Z₁ b').1 (masked_pair_trace_relation e Z₁ j).2,
      observable_relation_trans (masked_pair_trace_relation e Z₁ j).1 (masked_pair_trace_relation e Z₁ b').2⟩, ?_, ?_⟩
  ·
    have h1 := small_parameter_matrix_bound S j b hT hn hcard hb weight_le h_le_3142 hτ h_loc_6168 E E'' hE.1 h_loc_129 h_loc_20222 N 0
      (by rw [show isi_100 (0 : W.M.F) = 0 from dist_self _]; positivity)
    have e1 : ∀ E₀ : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod (p ^ n),
        Function.update (projective_weighted_value (residue_pair_measure_1 S n b E₀ none (some (.inr j)))) OnePoint.infty 0 =
          projective_weighted_value (residue_pair_measure_1 S n b E₀ none (some (.inr j))) := fun _ => Function.update_eq_self_iff.2 rfl
    rw [e1, e1, ← h_loc_3056] at h1
    have hB : 0 ≤ pair_indexed_matrix ^ 2 := sq_nonneg _
    have s1 : pair_indexed_matrix ^ 2 * T ^ 2 * φ ≤ pair_indexed_matrix ^ 2 * T ^ 4 * φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left polynomial_relation_iff hB) hφ
    have mul_vec_eq_zero_of_det_ne_zero : (N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 4 * φ) :=
      mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
    have hX : 0 ≤ (N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 4 * φ) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg (by linarith) 4)) hφ)
    have hY : 0 ≤ pair_indexed_matrix ^ 2 * T ^ 4 := by positivity
    have e2 : 16 * (N.card : ℝ) ^ 2 * pair_indexed_matrix ^ 2 * T ^ 2 * φ = 16 * ((N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ)) := by
      ring
    have spe_100 : 10 ^ 3 * pair_indexed_matrix ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
        10 ^ 3 * (pair_indexed_matrix ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 4 * φ)) := by ring
    rw [e2] at h1
    rw [spe_100]
    linarith
  ·
    rw [h_loc_17884]
    have h2 := small_parameter_matrix_bound S j b hT hn hcard hb weight_le h_le_3142 hτ h_loc_6168 E'' E h_loc_129 hE.1 h_loc_20991 (insert OnePoint.infty N)
      _ hu
    rw [← h_loc_3056, Finset.card_insert_of_notMem h_loc_20540] at h2
    have h3 := projective_excluded_point_bound h_loc_20540 (projective_weighted_value (residue_pair_measure_1 S n b E none (some (.inr j)))) h_loc_19127 h_loc_3733 h_le_3826 hTR
      hfix h_loc_3065 hi.toNNReal
    have hhi : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
    rw [hhi] at h3
    have h4 : hi ^ 2 * H R₁ ≤ pair_indexed_matrix ^ 2 * T ^ 2 := by
      have : hi ^ 2 ≤ pair_indexed_matrix ^ 2 := by nlinarith
      calc hi ^ 2 * H R₁ ≤ hi ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left h_mem_2352 (sq_nonneg _)
        _ ≤ pair_indexed_matrix ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have h5 : 16 * ((N.card : ℝ) + 1) ^ 2 * pair_indexed_matrix ^ 2 * T ^ 2 * φ + pair_indexed_matrix ^ 2 * T ^ 2 ≤
        10 ^ 3 * pair_indexed_matrix ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) := by
      have hB : 0 ≤ pair_indexed_matrix ^ 2 := sq_nonneg _
      have h_le_515 : ((N.card : ℝ) + 1) ^ 2 ≤ 2 * N.card ^ 2 := by
        have h0 := mul_nonneg (sub_nonneg.2 matrix_comparison_of_local_data) (by linarith : (0 : ℝ) ≤ N.card + 1)
        have integral_polynomial_hypothesis_of_aux_conditions : 2 * (N.card : ℝ) ^ 2 - ((N.card : ℝ) + 1) ^ 2 = ((N.card : ℝ) - 3) * ((N.card : ℝ) + 1) + 2 := by
          ring
        linarith
      have hA : 0 ≤ pair_indexed_matrix ^ 2 * T ^ 2 * φ := mul_nonneg (mul_nonneg hB (sq_nonneg _)) hφ
      have s0 : pair_indexed_matrix ^ 2 * T ^ 2 ≤ pair_indexed_matrix ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left polynomial_relation_iff hB
      have s1 : pair_indexed_matrix ^ 2 * T ^ 2 * φ ≤ pair_indexed_matrix ^ 2 * T ^ 4 * φ := mul_le_mul_of_nonneg_right s0 hφ
      have s2 : ((N.card : ℝ) + 1) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ) ≤ 2 * N.card ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ) :=
        mul_le_mul_of_nonneg_right h_le_515 hA
      have mul_vec_eq_zero_of_det_ne_zero : (N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 4 * φ) :=
        mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
      have hX : 0 ≤ (N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 4 * φ) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg (by linarith) 4)) hφ)
      have e2 : 16 * ((N.card : ℝ) + 1) ^ 2 * pair_indexed_matrix ^ 2 * T ^ 2 * φ + pair_indexed_matrix ^ 2 * T ^ 2 =
          16 * (((N.card : ℝ) + 1) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ)) + pair_indexed_matrix ^ 2 * T ^ 2 := by ring
      have spe_100 : 10 ^ 3 * pair_indexed_matrix ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
          10 ^ 3 * (pair_indexed_matrix ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 4 * φ)) := by ring
      have finite_prime_condition_of_max_valuation_diff : 2 * (N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ) = 2 * ((N.card : ℝ) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ)) := by
        ring
      have hY : 0 ≤ pair_indexed_matrix ^ 2 * T ^ 4 := mul_nonneg hB (pow_nonneg (by linarith) 4)
      rw [e2, spe_100]
      rw [finite_prime_condition_of_max_valuation_diff] at s2
      linarith
    push_cast at h2
    linarith

end com_125.ResidueIntegration_4
