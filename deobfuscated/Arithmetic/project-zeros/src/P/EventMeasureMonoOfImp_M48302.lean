module
public import P.FinsetSumMemCone_M52545
public import P.PrimePowerLiftConditionReindex_M74183
import P.InjectiveMapCoefficientCondition_M11781
import P.ExistsBoundedAnnihilatorOfAeval_M42762
import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueFamilyBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone

theorem progression_lt_bound {m g j b : ℕ} (hg : g < m) (hj : j < b / m) : g + m * j < b := by
  have h1 : m * (j + 1) ≤ m * (b / m) := Nat.mul_le_mul_left m hj
  have h2 : m * (b / m) ≤ b := Nat.mul_div_le b m
  nlinarith

theorem card_modulus_fiber_lower_bound {Pl Γ : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Γ] {q : Pl → ℕ} [∀ π, NeZero (q π)]
    (m : ℕ) [NeZero m] (γ : Pl → ZMod m) :
    Fintype.card Γ * ∏ π, (q π / m) ≤
      Fintype.card {a : (∀ π, ZMod (q π)) × Γ // (fun π => (((a.1 π).val : ℕ) : ZMod m)) = γ} := by
  classical
  let g : Γ × (∀ π, Fin (q π / m)) →
      {a : (∀ π, ZMod (q π)) × Γ // (fun π => (((a.1 π).val : ℕ) : ZMod m)) = γ} :=
    fun x => ⟨(fun π => (((γ π).val + m * (x.2 π : ℕ) : ℕ) : ZMod (q π)), x.1), by
      funext π
      have hlt : (γ π).val + m * (x.2 π : ℕ) < q π := progression_lt_bound (ZMod.val_lt _) (x.2 π).2
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      push_cast
      simp [ZMod.natCast_self, ZMod.natCast_zmod_val]⟩
  have hg : Function.Injective g := by
    rintro ⟨y, j⟩ ⟨y', j'⟩ h
    simp only [g, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext h2 (funext fun π => ?_)
    have e := congrArg ZMod.val (congrFun h1 π)
    have hlt := progression_lt_bound (ZMod.val_lt (γ π)) (j π).2
    have hlt' := progression_lt_bound (ZMod.val_lt (γ π)) (j' π).2
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] at e
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel e))
  have := Fintype.card_le_of_injective g hg
  simpa [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin] using this

theorem one_sub_prod_le_sum {ι : Type} (s : Finset ι) (a b : ι → ℝ) (analytic_polynomial_condition_of_special_linear : ∀ i ∈ s, 0 ≤ b i)
    (hb1 : ∀ i ∈ s, b i ≤ 1) (hab : ∀ i ∈ s, 1 - a i ≤ b i) : 1 - ∏ i ∈ s, b i ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have ih' := ih (fun i hi => analytic_polynomial_condition_of_special_linear i (Finset.mem_insert_of_mem hi)) (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hab i (Finset.mem_insert_of_mem hi))
    have hP1 : ∏ i ∈ s, b i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => analytic_polynomial_condition_of_special_linear i (Finset.mem_insert_of_mem hi)) (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
    have hbj := hab j (Finset.mem_insert_self j s)
    have h_loc_11893 := hb1 j (Finset.mem_insert_self j s)
    have hc := mul_le_mul_of_nonneg_left hP1 (sub_nonneg.mpr h_loc_11893)
    nlinarith

theorem event_measure_mono_of_imp {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B :=
  measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem joint_residue_uniformization {K : Type} [Field K] (W : NormalizedMeasureAction K) {Pl Γ : Type} [Fintype Pl] [DecidableEq Pl]
    [Fintype Γ] [Nonempty Γ] {q : Pl → ℕ} [∀ π, NeZero (q π)] (m : ℕ) [NeZero m] (X : characteristic_locus → ∀ π, ZMod (q π))
    (Y : characteristic_locus → Γ) (h : siegel_uniformization_1 (exi_114 X Y)) {τ L : ℝ} (hτ : ∑ π, (m : ℝ) / q π ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hL : Real.log (Fintype.card ((∀ π, ZMod (q π)) × Γ)) ≤ L) :
    ∃ (k : ℕ) (R : characteristic_locus → Fin k), Loc R ∧
      dist (witt_lift_matrix_condition W (exi_114 X Y)) (witt_lift_matrix_condition W (fun o π => (((X o π).val : ℕ) : ZMod m)) ⊞₂ witt_lift_matrix_condition W R) ≤ 4 * exists_uniform_approximation_exponent τ L := by
  classical
  let f : (∀ π, ZMod (q π)) × Γ → (∀ π : Pl, ZMod m) := fun a π => (((a.1 π).val : ℕ) : ZMod m)
  have tan_101 : ∀ π, (0 : ℝ) < q π := fun π => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q π))
  have h_lt_203 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have parabolic_lie_automorphism_iff_real : ∀ π, (m : ℝ) / q π ≤ 1 / 2 := fun π =>
    ((Finset.single_le_sum (f := fun π => (m : ℝ) / q π) (fun i _ => by positivity) (Finset.mem_univ π)).trans
      hτ).trans hτ2
  have h_loc_2278 : ∀ π, 2 * m ≤ q π := by
    intro π
    have h1 := parabolic_lie_automorphism_iff_real π
    rw [div_le_iff₀ (tan_101 π)] at h1
    have h2 : (2 * m : ℝ) ≤ q π := by linarith only [h1]
    exact_mod_cast h2
  have height_ratio_le : ∀ π, 1 ≤ q π / m := fun π =>
    (Nat.le_div_iff_mul_le h_lt_203).mpr (by have := h_loc_2278 π; omega)
  set k : ℕ := Fintype.card Γ * ∏ π, (q π / m) with hk
  have val_151 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero Fintype.card_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun π _ => by have := height_ratio_le π; omega))
  haveI : Nonempty (Fin k) := ⟨⟨0, val_151⟩⟩
  obtain ⟨ψ, hψ, h_loc_4232⟩ := ExtendedRiemannHypothesis_1.BlockNormalForm.BlockIndexing.exists_injective_fiber_selection f k
    (fun γ => by convert card_modulus_fiber_lower_bound (Γ := Γ) (q := q) m γ using 1)
  obtain ⟨V, hV, h_loc_13166⟩ := ExtendedRiemannHypothesis_1.BlockNormalForm.BlockIndexing.exists_uniform_partial_inverse ψ hψ h
  have hpr := ExtendedRiemannHypothesis_1.BlockNormalForm.BlockIndexing.probability_outside_range ψ hψ h
  have hb : ∀ π, 1 - (m : ℝ) / q π ≤ (m : ℝ) * ((q π / m : ℕ) : ℝ) / q π := by
    intro π
    have h1 : (q π : ℝ) < m * (((q π / m : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ (q π) h_lt_203
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (tan_101 π)]
    linarith only [h1]
  have hb1 : ∀ π, (m : ℝ) * ((q π / m : ℕ) : ℝ) / q π ≤ 1 := fun π =>
    (div_le_one (tan_101 π)).mpr (by exact_mod_cast Nat.mul_div_le (q π) m)
  have h_loc_12721 : (Fintype.card ((∀ π : Pl, ZMod m) × Fin k) : ℝ) / Fintype.card ((∀ π, ZMod (q π)) × Γ) =
      ∏ π, ((m : ℝ) * ((q π / m : ℕ) : ℝ) / q π) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, Fintype.card_fin, hk]
    simp only [ZMod.card]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
    have hQ : (0 : ℝ) < ∏ π, (q π : ℝ) := Finset.prod_pos fun π _ => tan_101 π
    field_simp
  have h_loc_4484 : thi_100 (fun ω => exi_114 X Y ω ∉ Set.range ψ) ≤ τ := by
    rw [hpr, h_loc_12721]
    exact (one_sub_prod_le_sum Finset.univ _ _ (fun π _ => by positivity) (fun π _ => hb1 π)
      (fun π _ => hb π)).trans hτ
  obtain ⟨dedekind_valuation, double_le_scaled_pow, hI⟩ := Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures.uniform_marginals_and_independence hV
  refine ⟨k, Prod.snd ∘ V, double_le_scaled_pow.1, ?_⟩
  have h_loc_4242 : Loc X := Loc.smooth_curve_pair_function h.1 (observable_relation_prime_power_zero_one X Y)
  have exists_normalized_moment_derivative : dist (witt_lift_matrix_condition W (exi_114 X Y)) (witt_lift_matrix_condition W (ψ ∘ V)) ≤ 2 * exists_uniform_approximation_exponent τ L := by
    refine dist_le_of_rare_disagreement_1 W h.1 (Loc.comp hV.1 ψ) ((event_measure_mono_of_imp ?_).trans h_loc_4484) hτ2 hL
    intro ω eva_108 hmem
    exact eva_108 (h_loc_13166 ω hmem).symm
  have hcM : Fintype.card (∀ π : Pl, ZMod m) ≤ Fintype.card ((∀ π, ZMod (q π)) × Γ) := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    simp only [ZMod.card]
    calc ∏ h_arg_6281 : Pl, m ≤ ∏ π, q π := Finset.prod_le_prod fun π _ => by
            have := h_loc_2278 π; omega
      _ ≤ (∏ π, q π) * Fintype.card Γ := Nat.le_mul_of_pos_right _ Fintype.card_pos
  have h_loc_23854 : Real.log (Fintype.card (∀ π : Pl, ZMod m)) ≤ L :=
    (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hcM)).trans hL
  have has_deriv_at_linear_mul_difference : dist (witt_lift_matrix_condition W (Prod.fst ∘ V)) (witt_lift_matrix_condition W (fun o π => (((X o π).val : ℕ) : ZMod m))) ≤ 2 * exists_uniform_approximation_exponent τ L := by
    refine dist_le_of_rare_disagreement_1 W dedekind_valuation.1 (Loc.comp h_loc_4242 fun x π => (((x π).val : ℕ) : ZMod m))
      ((event_measure_mono_of_imp ?_).trans h_loc_4484) hτ2 h_loc_23854
    intro ω eva_108 hmem
    apply eva_108
    have e1 := h_loc_4232 (V ω)
    rw [h_loc_13166 ω hmem] at e1
    exact e1.symm
  have h_mem_661 : witt_lift_matrix_condition W (ψ ∘ V) = witt_lift_matrix_condition W (Prod.fst ∘ V) ⊞₂ witt_lift_matrix_condition W (Prod.snd ∘ V) := by
    rw [valuation_matrix_eq_of_same_fibers (W := W) (Z := ψ ∘ V) (Z' := V) (observable_relation_comp_1 V ψ) (fun ω ω' e => hψ e)]
    exact (independent_sum_and_orthogonality (W := W) hI).1
  calc dist (witt_lift_matrix_condition W (exi_114 X Y)) (witt_lift_matrix_condition W (fun o π => (((X o π).val : ℕ) : ZMod m)) ⊞₂ witt_lift_matrix_condition W (Prod.snd ∘ V))
      ≤ dist (witt_lift_matrix_condition W (exi_114 X Y)) (witt_lift_matrix_condition W (ψ ∘ V)) +
          dist (witt_lift_matrix_condition W (ψ ∘ V)) (witt_lift_matrix_condition W (fun o π => (((X o π).val : ℕ) : ZMod m)) ⊞₂ witt_lift_matrix_condition W (Prod.snd ∘ V)) :=
        dist_triangle _ _ _
    _ ≤ 2 * exists_uniform_approximation_exponent τ L + (2 * exists_uniform_approximation_exponent τ L + 0) := by
        refine add_le_add exists_normalized_moment_derivative ?_
        rw [h_mem_661]
        refine (Ari_102.MetricCone.dist_translate_scaled_sum _ _ _ _).trans (add_le_add has_deriv_at_linear_mul_difference ?_)
        rw [dist_self]
    _ = 4 * exists_uniform_approximation_exponent τ L := by ring

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueFamilyBounds
