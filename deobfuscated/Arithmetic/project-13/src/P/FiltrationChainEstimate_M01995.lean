import P.AdmissiblePairOfWeightNonpos_M74285
import P.LiftedFiltrationMono_M80197
import P.LocalComponentLifting_M78262

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

namespace admissible_pair_prime_residue_condition

theorem geometric_projection_bound {q l : ℕ} {J : Finset prime_measure_index} (h : sum_sq_norm_inner_matrix_mul_vec_eq q l ∈ J) : observable_relation (exists_geometric_bound_of_generators q l) (fin_110 J) :=
  FiniteSetMeasure.trace_bound_observable_of_projection ((depends_on_single_prime_index q l).mono (by simpa using h))

theorem residue_reindex_projection {g : residue_coordinate_space} {J : Finset prime_measure_index} (h : Renaming g.1 J) :
    observable_relation (prime_power_lift_condition_reindex g (fin_110 J)) (fin_110 J) :=
  fun ω ω' e => by
    have key := (FiniteSetMeasure.supported_action_iff.1 h.exi_104).2 ω ω' fun n hn => congrFun e ⟨n, hn⟩
    exact funext fun n => key n.1 n.2

theorem strict_anti_of_geometric_decay {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (blo_104 : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (rat_norm_inv_two_le_one : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have pos : (0 : ℝ) < q (b + 1) := by
        exact_mod_cast (by linarith [rat_norm_inv_two_le_one (b + 1)] : 0 < q (b + 1))
      have exi_138 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ blo_104 (by norm_num)
      exact_mod_cast (show (q (b + 1) : ℝ) < q b by nlinarith)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
    · exact step.trans (ih h (by omega))
    · exact h ▸ step

theorem projective_chain_estimate {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : ProjectiveKobayashiChain n q) {I : Finset prime_measure_index} {u : W.M.F} {e m J : ℝ} (blo_104 : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (rat_norm_inv_two_le_one : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) (hm : m * J ^ 5 ≤ q n) :
    ∀ r ≤ n, ∃ γ : residue_coordinate_space, Renaming γ.1 (insert (c.name n) I) ∧ dist (γ • u) u ≤ r * e ∧
      (∀ k < n - r, prime_power_lift_condition_reindex γ (c.X k) = c.X k) ∧
      ∀ {Γ : Type} (T : characteristic_locus → Γ) (S : Γ → ℤ) (τ : residue_coordinate_space), Indep T (fin_110 (insert (c.name n) I)) →
        (∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m) → prime_power_lift_condition_reindex τ (fin_110 I) = fin_110 I →
        prime_power_lift_condition_reindex τ (c.X n) = valuation_of_directional_difference (c.X n) (S ∘ T) →
        thi_100 (fun ω => prime_power_lift_condition_reindex τ (prime_power_lift_condition_reindex γ (c.X (n - r))) ω ≠ valuation_of_directional_difference (prime_power_lift_condition_reindex γ (c.X (n - r)))
                 (fun ω => (p : ℤ) ^ r * S (T ω)) ω)
          ≤ r * J⁻¹ ^ 5 := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, Renaming.tendsto_of_flat_valuation_transfer _, by simp, fun k _ => rfl, fun T S τ _ _ _ h_ne_zero_165 => ?_⟩
    refine (ModularMeasure_3.event_functional_mono fun ω h => ?_).trans
        (le_of_eq (by simp [thi_100]) : thi_100 (fun _ => False) ≤ _)
    apply h
    rw [Nat.sub_zero, FiniteSetMeasure.residue_reindex_one, h_ne_zero_165]
    simp [valuation_of_directional_difference]
  | succ r ih =>
    intro hr
    obtain ⟨γ, h_loc_19848, h_le_6031, h_loc_21995, h_loc_6140⟩ := ih (by omega)
    set k := n - (r + 1) with hk
    have analytic_bound_of_normalizer_reduction : k < n := by omega
    have val_151 : n - r = k + 1 := by omega
    let i : Fin n := ⟨k, analytic_bound_of_normalizer_reduction⟩
    let B := c.box i
    have prime_level : B.prime_level = c.idx k := (c.level_seven_fiber_relations i).1
    have prime_exponent : B.prime_exponent = c.idx (k + 1) := (c.level_seven_fiber_relations i).2
    have coordinate_variable : prime_power_lift_condition_reindex (B.g p) (c.X k) = valuation_of_directional_difference (c.X k) fun ω => (p : ℤ) * exists_uniform_adjoint_residual_bound (c.X (k + 1)) ω := by
      have := B.coordinate_variable p
      rw [prime_level, prime_exponent] at this
      simpa using this
    have sub : ({sum_sq_norm_inner_matrix_mul_vec_eq (q k) B.prime_level, sum_sq_norm_inner_matrix_mul_vec_eq (q (k + 1)) B.prime_exponent} : Finset prime_measure_index) ⊆ insert (c.name n) I := by
      rw [prime_level, prime_exponent]
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact Finset.mem_insert_of_mem (hI k analytic_bound_of_normalizer_reduction)
      · rw [Finset.mem_singleton.1 ha]
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact Finset.mem_insert_of_mem (hI (k + 1) h)
        · have : k + 1 = n := by omega
          rw [this]
          exact Finset.mem_insert_self _ _
    refine ⟨γ * B.g p, h_loc_19848.mul ((B.exists_polynomial_lift_with_support p).mono sub), ?_, fun k' hk' => ?_, ?_⟩
    · rw [mul_smul]
      have h1 : dist (γ • B.g p • u) (γ • u) = dist (B.g p • u) u := _root_.dist_smul γ _ _
      have h2 := he i
      calc dist (γ • B.g p • u) u ≤ dist (γ • B.g p • u) (γ • u) + dist (γ • u) u :=
            dist_triangle _ _ _
        _ ≤ e + r * e := by linarith
        _ = ((r + 1 : ℕ) : ℝ) * e := by push_cast; ring
    · rw [FiniteSetMeasure.reindex_mul]
      have eva_108 : c.name k' ∉ ({sum_sq_norm_inner_matrix_mul_vec_eq (q k) B.prime_level, sum_sq_norm_inner_matrix_mul_vec_eq (q (k + 1)) B.prime_exponent} : Finset prime_measure_index) := by
        rw [prime_level, prime_exponent]
        have a1 := admissible_pair_prime_residue_condition.strict_anti_of_geometric_decay blo_104 hq rat_norm_inv_two_le_one (show k' < k by omega) (by omega)
        have a2 := admissible_pair_prime_residue_condition.strict_anti_of_geometric_decay blo_104 hq rat_norm_inv_two_le_one (show k' < k + 1 by omega) (by omega)
        have evr_100 := rat_norm_inv_two_le_one k
        have blm_100 := rat_norm_inv_two_le_one (k + 1)
        intro hmem
        rcases Finset.mem_insert.1 hmem with h | h
        · have := congrArg Prod.fst h
          simp only [ProjectiveKobayashiChain.name, sum_sq_norm_inner_matrix_mul_vec_eq] at this
          omega
        · have := congrArg Prod.fst (Finset.mem_singleton.1 h)
          simp only [ProjectiveKobayashiChain.name, sum_sq_norm_inner_matrix_mul_vec_eq] at this
          omega
      rw [Renaming.reindex_eq_self_of_depends_on (B.exists_polynomial_lift_with_support p) (Finset.disjoint_singleton_right.2 eva_108) (depends_on_single_prime_index _ _)]
      exact h_loc_21995 k' (by omega)
    · intro Γ T S τ hT hS h_loc_13156 h_ne_zero_165
      set Y := prime_power_lift_condition_reindex γ (c.X (k + 1)) with hY
      have h_loc_6230 : prime_power_lift_condition_reindex γ (c.X k) = c.X k := h_loc_21995 k (by omega)
      have h_loc_11977 : prime_power_lift_condition_reindex τ (c.X k) = c.X k := reindex_eq_of_observable h_loc_13156 (admissible_pair_prime_residue_condition.geometric_projection_bound (hI k analytic_bound_of_normalizer_reduction))
      have form : prime_power_lift_condition_reindex (γ * B.g p) (c.X k) = fun ω =>
          c.X k ω + (((p : ℤ) * exists_uniform_adjoint_residual_bound Y ω : ℤ) : ZMod (q k)) := by
        rw [FiniteSetMeasure.reindex_mul, coordinate_variable]
        funext ω
        have := congrFun h_loc_6230 ω
        simp only [prime_power_lift_condition_reindex, Function.comp_apply, valuation_of_directional_difference] at this ⊢
        rw [this]
        rfl
      have hS' : ∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
        refine le_trans ?_ (hS ω)
        have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
        push_cast
        rw [pow_succ, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ))]
        have := mul_le_mul_of_nonneg_left p1
          (mul_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r) (abs_nonneg ((S (T ω) : ℝ))))
        linarith
      have h_loc_10345 := h_loc_6140 T S τ hT hS' h_loc_13156 h_ne_zero_165
      rw [val_151] at h_loc_10345
      have h_loc_3335 : siegel_uniformization_1 Y := (ResidueSums.uniformization_of_modulus_ge_two (rat_norm_inv_two_le_one (k + 1)) _).prime_power_lift_condition_reindex γ
      have h_loc_22051 : observable_relation Y (fin_110 (insert (c.name n) I)) := by
        have combine_arithmetic_bounds : c.name (k + 1) ∈ insert (c.name n) I := by
          rcases Nat.lt_or_ge (k + 1) n with h | h
          · exact Finset.mem_insert_of_mem (hI (k + 1) h)
          · have : k + 1 = n := by omega
            rw [this]
            exact Finset.mem_insert_self _ _
        exact ModularMeasure_3.observable_relation_trans (FiniteWeights_9.residue_reindex_preserves_relation (admissible_pair_prime_residue_condition.geometric_projection_bound combine_arithmetic_bounds) γ)
          (admissible_pair_prime_residue_condition.residue_reindex_projection h_loc_19848)
      have h_loc_4231 : Indep Y fun ω => (p : ℤ) ^ r * S (T ω) :=
        Indep.mono hT.symm h_loc_22051 (FiniteMeasureModels.observable_relation_comp_1 T fun g => (p : ℤ) ^ r * S g)
      have h_loc_19676 := measure_lift_add_error_le h_loc_3335 h_loc_4231 hS'
      have h_loc_6925 : (q n : ℝ) ≤ q (k + 1) := by
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact_mod_cast (admissible_pair_prime_residue_condition.strict_anti_of_geometric_decay blo_104 hq rat_norm_inv_two_le_one h le_rfl).le
        · have : k + 1 = n := by omega
          rw [this]
      have scaling_factor_pos : (0 : ℝ) < q (k + 1) := by
        exact_mod_cast (by linarith [rat_norm_inv_two_le_one (k + 1)] : 0 < q (k + 1))
      have h_loc_14508 : (0 : ℝ) < J := by linarith
      have wrap : m / q (k + 1) ≤ J⁻¹ ^ 5 := by
        rw [div_le_iff₀ scaling_factor_pos, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
      refine (ModularMeasure_3.event_functional_mono fun ω h => ?_).trans
          ((ModularMeasure_3.measure_or_le h_loc_10345 (h_loc_19676.trans wrap)).trans
        (le_of_eq (by push_cast; ring)))
      by_contra hc
      simp only [not_or, ne_eq, not_not] at hc
      apply h
      rw [form]
      have e1 := hc.1
      have e2 := hc.2
      have lhs : prime_power_lift_condition_reindex τ (fun ω => c.X k ω + (((p : ℤ) * exists_uniform_adjoint_residual_bound Y ω : ℤ) : ZMod (q k))) ω =
          c.X k ω + (((p : ℤ) * exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex τ Y) ω : ℤ) : ZMod (q k)) := by
        have := congrFun h_loc_11977 ω
        simp only [prime_power_lift_condition_reindex, Function.comp_apply] at this ⊢
        rw [this]
        rfl
      rw [lhs]
      have spe_100 : exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex τ Y) ω = exists_uniform_adjoint_residual_bound Y ω + (p : ℤ) ^ r * S (T ω) := by
        rw [← e2]
        simp only [exists_uniform_adjoint_residual_bound]
        rw [show prime_power_lift_condition_reindex τ Y ω = valuation_of_directional_difference Y (fun ω => (p : ℤ) ^ r * S (T ω)) ω from e1]
      simp only [valuation_of_directional_difference, spe_100]
      push_cast
      ring

theorem chain_estimate_of_scale_gap {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : ProjectiveKobayashiChain n q) {I : Finset prime_measure_index} {u : W.M.F} {e m J : ℝ} (blo_104 : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (rat_norm_inv_two_le_one : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (hnI : c.name n ∉ I) (hu : bou_100 (fin_110 I) u) (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e)
    (hm : m * J ^ 5 ≤ q n) (h_mem_733 : (n : ℝ) ≤ J) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ fin_110 (insert (c.name n) I) = c.X i) {a : ℝ≥0} (ha : (a : ℝ) ≤ 2) :
    EquivariantAnalyticProjection (fin_110 (insert (c.name n) I)) x (a • u) (n - i) m J (4 * n * e) := by
  intro Γ T S hT hS
  set Z := fin_110 (insert (c.name n) I) with int_109
  have combine_arithmetic_bounds : n - (n - (i : ℕ)) = (i : ℕ) := by omega
  obtain ⟨γ, h_loc_19848, h_le_6031, -, h_loc_6140⟩ := projective_chain_estimate c blo_104 hq rat_norm_inv_two_le_one hI he hm (n - i) (by omega)
  rw [combine_arithmetic_bounds] at h_loc_6140
  set S' : Γ → ℤ := fun g => S g / (p : ℤ) ^ (n - (i : ℕ))
  have height_ratio_le : ∀ ω, (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) = S (T ω) :=
      fun ω => Int.mul_ediv_cancel' (hS ω).2
  have h_loc_7211 : siegel_uniformization_1 Z := finite_projection_uniformization _
  have h_loc_12457 : Indep (prime_power_lift_condition_reindex γ Z) T := Indep.mono hT.symm (residue_reindex_projection h_loc_19848)
      (FiniteMeasureModels.random_variable_relation_refl T)
  obtain ⟨γ₁, h_arg_7559, h_arg_2802⟩ := FiniteMeasureModels.weight_three_modular_form_comparison (h_loc_7211.1.exi_114 hT.1)
      ((h_loc_7211.prime_power_lift_condition_reindex γ).1.exi_114 hT.1)
    (FiniteMeasureModels.joint_law_eq_of_uniform_indep hT.symm h_loc_12457
        (FiniteMeasureModels.uniformizations_equivalent h_loc_7211 (h_loc_7211.prime_power_lift_condition_reindex γ)) fun _ => rfl)
  have h_loc_14975 : Indep (c.X n) (fin_110 I) :=
    indep_of_disjoint_supports (depends_on_single_prime_index _ _) (FiniteMeasureModels.finite_coordinate_projection_depends_on I)
        (Finset.disjoint_singleton_left.2 hnI)
  have h_loc_10763 : Indep (exi_114 (c.X n) (fin_110 I)) T :=
    Indep.mono hT.symm (ModularMeasure_3.observable_relation_pair_1 (geometric_projection_bound (Finset.mem_insert_self _ _))
      (FiniteWeights_1.trace_bound_observable_of_projection (Finset.subset_insert _ _))) (FiniteMeasureModels.random_variable_relation_refl T)
  have h_loc_18199 : Indep (c.X n) (exi_114 T (fin_110 I)) :=
    Indep.mono (indep_coordinate_complement h_loc_14975 h_loc_10763) (FiniteMeasureModels.random_variable_relation_refl _)
      fun ω ω' e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  obtain ⟨τ, h_ne_zero_165, h_loc_13876⟩ := exists_group_morphism_mul (f := fun ω => ((S' (T ω) : ℤ) : ZMod (q n)))
    (ResidueSums.uniformization_of_modulus_ge_two (rat_norm_inv_two_le_one n) _) h_loc_18199
    (ModularMeasure_3.observable_relation_trans (FiniteMeasureModels.observable_relation_comp_1 T fun g => ((S' g : ℤ) : ZMod (q n)))
      (FiniteMeasureModels.observable_relation_prime_power_zero_one T (fin_110 I)))
  have h_loc_24018 : prime_power_lift_condition_reindex τ T = T := funext fun ω => congrArg Prod.fst (congrFun h_loc_13876 ω)
  have h_loc_13156 : prime_power_lift_condition_reindex τ (fin_110 I) = fin_110 I := funext fun ω => congrArg Prod.snd (congrFun h_loc_13876 ω)
  have h_loc_3384 : prime_power_lift_condition_reindex γ₁⁻¹ T = T := by
    calc prime_power_lift_condition_reindex γ₁⁻¹ T = prime_power_lift_condition_reindex γ₁⁻¹ (prime_power_lift_condition_reindex γ₁ T) := by rw [h_arg_2802]
      _ = T := reindex_inv_reindex γ₁ T
  have h1 : prime_power_lift_condition_reindex γ₁ (c.X i) = prime_power_lift_condition_reindex γ (c.X i) := by
    rw [← hx]
    show x ∘ prime_power_lift_condition_reindex γ₁ Z = x ∘ prime_power_lift_condition_reindex γ Z
    rw [h_arg_7559]
  have measure_data_identity : siegel_uniformization_1 (c.X i) := ResidueSums.uniformization_of_modulus_ge_two (rat_norm_inv_two_le_one i) _
  have h_loc_16021 : (0 : ℝ) < J := by linarith
  refine ⟨γ₁⁻¹ * τ * γ₁, ⟨?_, ?_⟩, ?_⟩
  · rw [FiniteSetMeasure.reindex_mul, FiniteSetMeasure.reindex_mul, h_arg_2802, h_loc_24018, h_loc_3384]
  · have h_loc_16674 : valuation_of_directional_difference (c.X i) (S ∘ T) = prime_power_lift_condition_reindex γ₁⁻¹ (valuation_of_directional_difference (prime_power_lift_condition_reindex γ₁ (c.X i)) (S ∘ T)) := by
      calc valuation_of_directional_difference (c.X i) (S ∘ T) = valuation_of_directional_difference (prime_power_lift_condition_reindex γ₁⁻¹ (prime_power_lift_condition_reindex γ₁ (c.X i))) (S ∘ prime_power_lift_condition_reindex γ₁⁻¹ T) := by
            rw [reindex_inv_reindex, h_loc_3384]
        _ = prime_power_lift_condition_reindex γ₁⁻¹ (valuation_of_directional_difference (prime_power_lift_condition_reindex γ₁ (c.X i)) (S ∘ T)) := rfl
    have valuation_growth_of_local_bounds : Loc fun ω => prime_power_lift_condition_reindex τ (prime_power_lift_condition_reindex γ₁ (c.X i)) ω ≠ valuation_of_directional_difference (prime_power_lift_condition_reindex γ₁ (c.X i)) (S ∘ T) ω :=
      ResidueSums.loc_map_two ((measure_data_identity.prime_power_lift_condition_reindex γ₁).prime_power_lift_condition_reindex τ).1 ((measure_data_identity.prime_power_lift_condition_reindex γ₁).1.exi_114 hT.1)
        fun a b => a ≠ b.1 + ((S b.2 : ℤ) : ZMod (q i))
    rw [hx, FiniteSetMeasure.reindex_mul, FiniteSetMeasure.reindex_mul, h_loc_16674]
    rw [show (fun ω => prime_power_lift_condition_reindex γ₁⁻¹ (prime_power_lift_condition_reindex τ (prime_power_lift_condition_reindex γ₁ (c.X i))) ω ≠ prime_power_lift_condition_reindex γ₁⁻¹
        (valuation_of_directional_difference (prime_power_lift_condition_reindex γ₁ (c.X i)) (S ∘ T)) ω) =
      prime_power_lift_condition_reindex γ₁⁻¹ (fun ω => prime_power_lift_condition_reindex τ (prime_power_lift_condition_reindex γ₁ (c.X i)) ω ≠ valuation_of_directional_difference (prime_power_lift_condition_reindex γ₁ (c.X i)) (S ∘ T) ω) from rfl,
      frame_matrix_reindex_eq γ₁⁻¹ valuation_growth_of_local_bounds, h1]
    have hS' : ∀ ω, |(((p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
      rw [height_ratio_le]; exact (hS ω).1
    have key := h_loc_6140 T S' τ hT hS' h_loc_13156 h_ne_zero_165
    rw [show (fun ω => (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω)) = S ∘ T from funext height_ratio_le] at key
    refine key.trans ?_
    have hc : ((n - (i : ℕ) : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 (Nat.sub_le _ _)).trans h_mem_733
    calc ((n - (i : ℕ) : ℕ) : ℝ) * J⁻¹ ^ 5 ≤ J * J⁻¹ ^ 5 :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = J⁻¹ ^ 4 := by field_simp
      _ ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ blo_104.le)
          (by norm_num)
  · have h_loc_23122 : bou_100 Z u := hu.mono (FiniteWeights_1.trace_bound_observable_of_projection (Finset.subset_insert _ _))
    have h_loc_18691 : γ₁ • u = γ • u := by
      have := h_loc_23122 (γ⁻¹ * γ₁) (by rw [FiniteSetMeasure.reindex_mul, h_arg_7559, reindex_inv_reindex])
      rwa [mul_smul, inv_smul_eq_iff] at this
    have h_loc_5363 : τ • u = u := hu τ h_loc_13156
    have e0 : 0 ≤ e := dist_nonneg.trans (he ⟨0, by omega⟩)
    have hd : dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ 2 * (n * e) := by
      have conj : dist ((γ₁⁻¹ * τ * γ₁) • u) u = dist (τ • γ₁ • u) (γ₁ • u) := by
        rw [mul_smul, mul_smul, ← _root_.dist_smul γ₁, smul_inv_smul]
      rw [conj, h_loc_18691]
      have t1 : dist (τ • γ • u) (τ • u) = dist (γ • u) u := _root_.dist_smul τ _ _
      have t2 := dist_triangle (τ • γ • u) (τ • u) (γ • u)
      rw [t1, h_loc_5363, dist_comm u] at t2
      have hr : ((n - (i : ℕ) : ℕ) : ℝ) * e ≤ n * e :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) e0
      linarith
    rw [smul_comm _ a u, MetricCone.dist_smul_smul]
    have a0 : (0 : ℝ) ≤ a := a.2
    have eventually_map_ne_zero : 0 ≤ (n : ℝ) * e := by positivity
    calc (a : ℝ) * dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ a * (2 * (n * e)) :=
          mul_le_mul_of_nonneg_left hd a0
      _ ≤ 2 * (2 * (n * e)) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 4 * n * e := by ring

theorem scale_tolerance_pos_and_ratio_le {p : ℕ} {η : ℝ} {l : ℝ≥0} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) :
    0 < scale_tolerance η l ∧ ((l / scale_tolerance η l : ℝ≥0) : ℝ) ≤ 2 := by
  have exists_square_decomposition_of_quartic : (2 : ℝ) ≤ l := h.exists_square_decomposition_of_quartic
  have lower_scale_ge : (l : ℝ) / 2 ≤ lo η l := by
    rw [lo]
    nlinarith [h.eta_lt_quarter, h.eta_pos]
  have lo_pos_and_le : 0 < lo η l := by linarith
  have coe : ((scale_tolerance η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ lo_pos_and_le.le
  refine ⟨by rw [← NNReal.coe_pos, coe]; exact lo_pos_and_le, ?_⟩
  rw [NNReal.coe_div, coe, div_le_iff₀ lo_pos_and_le]
  linarith

theorem filtration_chain_estimate {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n : ℕ} {l : ℝ≥0}
    {η δ : ℝ}
    {D : CommonMeasureFamily W} (L : FiltrationBreakpoints D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : ProjectiveKobayashiChain n q)
    {I : Finset prime_measure_index}
    {u : W.M.F} (to_homogeneous_elimination_data : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hI : ∀ i < n, c.name i ∈ I) (hu : bou_100 (fin_110 I) u)
    (hA : UniformSectionFrameBounds L c I δ u) (h_loc_18057 : character_sum_eq_term_add_erase) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ fin_110 (insert (c.name n) I) = c.X i) :
    Moc_103 (fin_110 (insert (c.name n) I)) x ((l / scale_tolerance η l) • u) (fun E => l • L.G (n - i) E) (2 * δ) := by
  set Z := fin_110 (insert (c.name n) I) with int_109
  have h_loc_23122 : bou_100 Z u := hu.mono (FiniteWeights_1.trace_bound_observable_of_projection (Finset.subset_insert _ _))
  obtain ⟨E', hle_121, h_arg_11545⟩ := exists_independent_subset_rank_bound (Fin n → ZMod (p ^ n)) (finite_projection_uniformization (insert (c.name n) I)).1
  let xs : (characteristic_locus → Fin n → ZMod (p ^ n)) → Fin n → W.M.F :=
    fun E k => scale_tolerance η l • (L.G (n - k)).up n fun ω => E ω k
  have comp : ∀ {E : characteristic_locus → Fin n → ZMod (p ^ n)}, siegel_uniformization_1 E → ∀ k, siegel_uniformization_1 fun ω => E ω k :=
    fun {E} hE k => ((joint_iff_marginals_and_independence (E := fun k ω => E ω k)).1 hE).1 k
  have hxs : ∀ {E : characteristic_locus → Fin n → ZMod (p ^ n)}, siegel_uniformization_1 E → ∀ k, mem_polar_cone_1 (xs E k) ∧
      bou_100 (fun ω => E ω k) (xs E k) :=
    fun {E} hE k => ⟨((L.good _).equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _
        (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power (Nat.sub_le _ _) (comp hE k))).smul _,
      bounded_and_zero_smul (((L.good (n - k)).equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line
          (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power (Nat.sub_le _ _) (comp hE k))).mono
        (FiniteMeasureModels.observable_relation_comp_1 (fun ω => E ω k) (dist_le_of_rare_residue_error p (n - k)))) _⟩
  have h_loc_13749 : filtration_level_condition_bounded_filtration_map Z u = u := Had_100.pro_108 ((box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2) h_loc_23122
  have proj : ∀ {E : characteristic_locus → Fin n → ZMod (p ^ n)}, siegel_uniformization_1 E → Indep E Z →
      filtration_level_condition_bounded_filtration_map (exi_114 (fun ω => E ω i) Z) (truncated_geometric_transform L n E ⊞₂ u) = xs E i ⊞₂ u := by
    intro E hE h_subset_72
    have ideal_bound_term := ((joint_iff_marginals_and_independence (E := fun k ω => E ω k)).1 hE).2
    have peel : truncated_geometric_transform L n E = xs E i ⊞₂ prime_power_fiber_scaling_finset_sum (Finset.univ.erase i) (xs E) :=
      h_loc_18057 ideal_bound_term (hxs hE) (Finset.mem_univ i)
    obtain ⟨𝒦, h_loc_5357, hmem, hN⟩ := exists_pairing_cone_subset_polar ideal_bound_term (hxs hE)
    have preserved_under_nonneg_shift : mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum (Finset.univ.erase i) (xs E)) :=
      hN _ (BoxCone.prime_power_fiber_scaling_finset_sum ⟨h_loc_5357.zero, h_loc_5357.smul, h_loc_5357.box⟩ fun k _ => hmem k)
    have invariant_mem_algebra_map_range : bou_100 (fun ω (β : {β // β ≠ i}) => E ω β) (prime_power_fiber_scaling_finset_sum (Finset.univ.erase i) (xs E)) :=
      BoxCone.prime_power_fiber_scaling_finset_sum (box_cone_and_is_closed_of_bounded_parameters _).1 fun k hk =>
        (hxs hE k).2.mono fun ω ω' e => congrFun e ⟨k, (Finset.mem_erase.1 hk).1⟩
    have h_loc_18870 := FiniteAverages.indep_coordinate_complement (E := fun k ω => E ω k) hE i
    have h_loc_3543 : Indep (exi_114 (fun ω => E ω i) fun ω (β : {β // β ≠ i}) => E ω β) Z :=
      Indep.mono h_subset_72 (fun ω ω' e => by
        show (E ω i, fun β : {β // β ≠ i} => E ω β) = (E ω' i, fun β : {β // β ≠ i} => E ω' β)
        rw [e]) (FiniteMeasureModels.random_variable_relation_refl Z)
    rw [peel, bounded_polar_pair_condition h_loc_18870 h_loc_3543 (FiniteMeasureModels.random_variable_relation_refl Z) (hxs hE i).1
        (hxs hE i).2 preserved_under_nonneg_shift invariant_mem_algebra_map_range h_loc_23122,
      h_loc_13749]
  have h_loc_22038 : observable_relation (fun ω (k : Fin n) => derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X k)) ω) Z :=
      fun ω ω' e => funext fun k => by
    have hk : c.X k ω = c.X k ω' := geometric_projection_bound (Finset.mem_insert_of_mem (hI k k.2)) ω ω' e
    simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound]
    rw [hk]
  obtain ⟨hF₀, h_arg_5466⟩ := ModularMeasure_3.shift hle_121 h_arg_11545 h_loc_22038
  have hF : siegel_uniformization_1 fun ω (k : Fin n) => E' ω k + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X k)) ω := hF₀
  have h_loc_17884 : Indep (fun ω (k : Fin n) => E' ω k + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X k)) ω) Z := h_arg_5466
  have h_loc_15161 : observable_relation (fun ω => derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X i)) ω) Z := fun ω ω' e => congrFun (h_loc_22038 ω ω' e) i
  have congr : ∀ w : W.M.F, filtration_level_condition_bounded_filtration_map (exi_114 (fun ω => E' ω i + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X i)) ω) Z) w =
      filtration_level_condition_bounded_filtration_map (exi_114 (fun ω => E' ω i) Z) w := fun w => filtration_map_eq_of_mutual_observability
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have spe_100 := h_loc_15161 ω ω' e2
      simp only at spe_100
      exact Prod.ext (show E' ω i + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X i)) ω =
          E' ω' i + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X i)) ω' by
        rw [e1, spe_100]) e2)
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have spe_100 := h_loc_15161 ω ω' e2
      simp only at spe_100
      rw [spe_100] at e1
      exact Prod.ext (add_right_cancel e1) e2) w
  have above := hA E' hle_121 (Indep.mono h_arg_11545 (FiniteMeasureModels.random_variable_relation_refl _)
      (FiniteWeights_1.trace_bound_observable_of_projection (Finset.subset_insert _ _)))
  have key : dist (xs (fun ω k => E' ω k + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X k)) ω) i ⊞₂ u)
      (xs E' i ⊞₂ u) ≤ δ := by
    rw [← proj hF h_loc_17884, ← proj hle_121 h_arg_11545, congr]
    exact (dist_filtration_map_le_1 _ _ _).trans above
  set E₀ : characteristic_locus → ZMod (p ^ (n - i)) := dist_le_of_rare_residue_error p (n - i) ∘ fun ω => E' ω i with h_loc_16118
  have h_loc_5955 : (dist_le_of_rare_residue_error p (n - i) ∘ fun ω => E' ω i + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X i)) ω) =
      fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i))) := by
    funext ω
    have h_loc_7420 : x (Z ω) = c.X i ω := congrFun hx ω
    simp only [Function.comp_apply, h_loc_16118, h_loc_7420, derivation_residue_set, exists_uniform_adjoint_residual_bound, Int.cast_natCast]
    rw [residue_reduction_add (Nat.sub_le _ _), weighted_witt_coordinate_set_inclusion.residue_reduction_nat_cast (Nat.sub_le _ _)]
  obtain ⟨h_le_5, quotient_mem_of_mul_eq⟩ := scale_tolerance_pos_and_ratio_le to_homogeneous_elimination_data
  have h_loc_3179 : siegel_uniformization_1 E₀ := weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power (Nat.sub_le _ _) (comp hle_121 i)
  have h_loc_8936 : Indep E₀ Z :=
    Indep.mono h_arg_11545 (fun ω ω' e => by simp only [h_loc_16118, Function.comp_apply, e])
        (FiniteMeasureModels.random_variable_relation_refl Z)
  refine dist_of_independent_shift (frame_smul_equiv (L.good _).equivariant_filtration_assignment_of_approx.eqv l) (bounded_and_zero_smul h_loc_23122 _) h_loc_3179 h_loc_8936 ?_
  have scale : ∀ y : W.M.F, l • y ⊞₂ (l / scale_tolerance η l) • u = (l / scale_tolerance η l) • (scale_tolerance η l • y ⊞₂ u) :=
      fun y => by
    rw [smul_metric_cone_box, smul_smul, div_mul_cancel₀ _ h_le_5.ne']
  have d0 : 0 ≤ δ := dist_nonneg.trans key
  rw [scale, scale, MetricCone.dist_smul_smul]
  have commutator_of_weight_vector : dist (scale_tolerance η l • L.G (n - i)
      (fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i)))) ⊞₂ u)
      (scale_tolerance η l • L.G (n - i) E₀ ⊞₂ u) ≤ δ := by
    rw [← h_loc_5955]
    exact key
  calc ((l / scale_tolerance η l : ℝ≥0) : ℝ) * _ ≤ ((l / scale_tolerance η l : ℝ≥0) : ℝ) * δ :=
        mul_le_mul_of_nonneg_left commutator_of_weight_vector (by positivity)
    _ ≤ 2 * δ := mul_le_mul_of_nonneg_right quotient_mem_of_mul_eq d0

end admissible_pair_prime_residue_condition

theorem prime_residue_of_finset_condition (h_loc_18057 : character_sum_eq_term_add_erase) : admissible_pair_prime_residue_condition := by
  intro p _ _ W _ n l θ R t J m η δ e D L q _ c I u hnum to_homogeneous_elimination_data hq rat_norm_inv_two_le_one hI hnI hu hA he hm h_mem_733 i x hx
  have blo_104 : 1 < J := by nlinarith [hnum.exists_uniform_residue_bound.2.1, hnum.exists_uniform_residue_bound.2.2]
  exact ⟨admissible_pair_prime_residue_condition.chain_estimate_of_scale_gap c blo_104 hq rat_norm_inv_two_le_one hI hnI hu he hm h_mem_733 i x hx
      (admissible_pair_prime_residue_condition.scale_tolerance_pos_and_ratio_le to_homogeneous_elimination_data).2,
    admissible_pair_prime_residue_condition.filtration_chain_estimate L c to_homogeneous_elimination_data hI hu hA h_loc_18057 i x hx⟩

end w_arith.E.PrimePowerResidues

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain MetricCone
open w_arith.Pri_100 (Ari_100 hom_200)

namespace finite_residue_set_condition

theorem residue_error_measure_bound {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n j : ℕ} (hj : j ≤ n)
    {E : characteristic_locus → ZMod (p ^ n)}
    {V : characteristic_locus → ℤ} (h : prime_power_residue_family_condition s E V) :
    siegel_uniformization_1 (dist_le_of_rare_residue_error p j ∘ E) ∧ thi_100 (fun ω => (dist_le_of_rare_residue_error p j ∘ E) ω ≠ derivation_residue_set (p ^ j) V ω) ≤ s.J⁻¹ ^ 4 := by
  refine ⟨h.1.comp (residue_map_of_le hj), (ResidueSums.event_functional_mono fun ω eva_108 heq => eva_108 ?_).trans h.2⟩
  simp only [Function.comp_apply, dist_le_of_rare_residue_error, derivation_residue_set] at heq ⊢
  rw [heq, ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow p hj)]

end finite_residue_set_condition

theorem residue_set_of_independent_approximation (h_arg_5223 : residue_configuration_condition_1) (h_arg_8180 : finite_residue_condition)
    (h_arg_5958 : admissible_pair_residue_condition) (h_arg_7815 : independent_approximation_bound) : finite_residue_set_condition := by
  intro K A d C n a s _ _ _ 𝒮 Δ k j Q _ Z x v R B ς e δ b Y hA hs val_151 _ hj hQ wed_100 hR hB hsrc hY hper
  have ok := hs.ok
  have hL : w_arith.Pri_100.CountingScaleBounds s := w_arith.Pri_100.eventually_iff_affine_relations.1 w_arith.Pri_100.eventually_counting_scale_bounds s ok
  obtain ⟨C₁, rfl, height_bound_scaled_monomial⟩ := w_arith.Pri_100.exists_prime_measure_data (C₀ := 10) hA le_rfl 2
      (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  obtain ⟨C₂, rfl, h_loc_10773⟩ := w_arith.Pri_100.exists_eventual_scale_bound (n := n) (C₀ := 10) hA le_rfl 3
    (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  have hcop := w_arith.Pri_100.eventually_iff_affine_relations.1
    (w_arith.Pri_100.eventually_distance_bound_of_rationality (n := n) (C₀ := 10) hA le_rfl 3 (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))) s ok
  rw [w_arith.Pri_100.eventually_iff_affine_relations] at height_bound_scaled_monomial h_loc_10773
  have h_loc_1912 : ∀ p, Eqv ((Y p).up n) := fun p g E hE => (hY p).1 g _ (hE.comp (residue_map_of_le hj))
  have hJ2 : s.J ≤ s.J ^ 2 := le_self_pow₀ (hL.one_le_log_norm_discr_sum.trans hL.J) two_ne_zero
  have h_le_2706 : s.lam ^ 138 ≤ s.J := (hL.pow_le_span_bounded_monomials (by have := K.exponent_lower_bound; omega)).trans ok.2.2.1
  have h3 : R + s.lam * hom_200 s ^ 2 + 2 ≤ s.lam ^ 3 := by
    linarith [hL.scaled_square_le_lambda_sq, hL.norm_pow_sub_pow_lt_one (show 2 < 3 by omega), hL.one_le_relation_prime_pow 2]
  have hti : s.inu_100 3 ≤ s.inu_100 1 := hL.inverse_unit_intertwines_antitone (by omega)
  have h_loc_13663 := hL.inverse_unit_weight_le_one 3
  have key : ∀ V, EncodingSizeBounds s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.hom_100 n 10 k) →
      ∃ u, IsRat d u (R + s.lam * hom_200 s ^ 2 + 2) (B + s.lam ^ 138) ∧
        w_arith.Pri_100.CompatibleReductionLift 𝒮 (ς + 2 * s.inu_100 1) (e + δ + 4) u (fun p => (Y p).up n) V := by
    intro V h_loc_15316 hV
    rcases isEmpty_or_nonempty (TupleClosureAxioms 10 s.J) with hP | ⟨⟨p₀⟩⟩
    · exact ⟨v, wed_100.mono (by nlinarith [mul_nonneg hL.eventually_lambda_pos.le (sq_nonneg (hom_200 s))])
          (by linarith [hL.one_le_relation_prime_pow 138]),
        hol_101.mono hper (by linarith [hL.inverse_unit_bound_pos 1]) fun p => isEmptyElim p⟩
    have int_109 := (hsrc p₀).loc
    obtain ⟨g, -, hind⟩ := h_arg_5958 (T := fun _ : characteristic_locus => ()) (ResidueSums.indep_const_of_loc int_109).symm h_loc_15316.1
    set V' := prime_power_lift_condition_reindex g V
    have h_loc_1474 : Indep V' Z := ResidueSums.indep_of_observable_left hind fun _ _ e => congrArg Prod.fst e
    have h_loc_21717 : Loc V' := h_loc_15316.1.prime_power_lift_condition_reindex g
    have hW : siegel_uniformization_1 (valuation_of_directional_difference (x ∘ Z) V') := uniformization_of_indep (hsrc p₀).eventually_norm_sub_fderiv_le_second_variable
        (ResidueSums.indep_of_observable_left h_loc_1474.symm fun _ _ e => congrArg x e)
    have h_loc_18716 : w_arith.Pri_100.projective_point_field_condition s Q := by
      have h_loc_8826 := (h_arg_8180 hs).2.2.2.2.2.2.2
      have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
      have exh_100 : Real.log Q ≤ Real.log (size n s 0) := Real.log_le_log h_ne_zero_368 (by exact_mod_cast hQ)
      have hlo_200 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast hs.order
      unfold w_arith.Pri_100.projective_point_field_condition
      nlinarith
    obtain ⟨v₁, hv₁, -, residue_affine_eq⟩ := height_bound_scaled_monomial s ok _ v R B hW h_loc_18716 wed_100 (by linarith [hL.one_le_relation_prime_pow 2]) hB
    rw [show 3 * 2 + 11 = 17 from rfl] at hv₁
    obtain ⟨w, hw, -, cast_lift_eq⟩ := h_loc_10773 s ok 𝒮 V' v₁ _ _
        (fun p => b p ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (𝒮 p).W (valuation_of_directional_difference (x ∘ Z) V')) h_loc_21717 hv₁
      (by linarith) (by linarith [hL.pow_le_span_bounded_monomials (show 17 ≤ 138 by omega)])
    rw [show 30 * 3 + 47 = 137 from rfl] at hw
    have lift : w_arith.Pri_100.CompatibleReductionLift 𝒮 (ς + 2 * s.inu_100 1) (e + δ + 4) w (fun p => (Y p).up n) V' := by
      refine hol_101.mono ((hper.eve_100 residue_affine_eq).eve_100 cast_lift_eq) (by linarith) ?_
      rintro p ⟨⟨⟨hpe, hpd⟩, hp₁⟩, hp₂⟩ E hE
      obtain ⟨h_loc_22855, h_loc_16582⟩ := finite_residue_set_condition.residue_error_measure_bound hj hE
      have mab_100 := h_arg_7815 ((h_arg_5223 hs) p).1 hj (hsrc p) (hY p) hpd V' h_loc_1474
        (fun ω => by have := hV (g.1.symm ω); simp only [V', prime_power_lift_condition_reindex, Function.comp_apply];
                       linarith) _ h_loc_22855 h_loc_16582
      have h_loc_1503 : (𝒮 p).exi_102 (b p ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (𝒮 p).W (valuation_of_directional_difference (x ∘ Z) V')) =
          (𝒮 p).exi_102 (b p) ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) (valuation_of_directional_difference (x ∘ Z) V') := by
        rw [EquivariantResidueModel.map_pair_add, EquivariantResidueModel.map_nnreal_smul, EquivariantResidueModel.map_valuation_matrix_of_loc _ hW.1]
      rw [h_loc_1503] at hp₂
      have hb := dist_translate_scaled_sum (A.map_105 p.1 v) (s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) (valuation_of_directional_difference (x ∘ Z) V')) ((𝒮 p).exi_102 (b p))
        (s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) (valuation_of_directional_difference (x ∘ Z) V'))
      rw [dist_self] at hb
      rw [← (𝒮 p).dist_embedding_eq] at mab_100
      have := dist_triangle (A.map_105 p.1 w) ((𝒮 p).exi_102 (scaled_integer_observable Z x (b p) s.height_one_prime_weight V'))
          ((𝒮 p).exi_102 ((Y p).up n E))
      have := dist_triangle (A.map_105 p.1 v₁) (A.map_105 p.1 v ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) (valuation_of_directional_difference (x ∘ Z) V'))
        ((𝒮 p).exi_102 (b p) ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) (valuation_of_directional_difference (x ∘ Z) V'))
      change dist _ ((𝒮 p).exi_102 (scaled_integer_observable Z x (b p) s.height_one_prime_weight V')) ≤ _ at hp₂
      change dist _ ((𝒮 p).exi_102 ((Y p) (dist_le_of_rare_residue_error p.1 j ∘ E))) ≤ _ at mab_100
      change dist _ ((𝒮 p).exi_102 ((Y p) (dist_le_of_rare_residue_error p.1 j ∘ E))) ≤ _
      linarith
    refine ⟨g⁻¹ • w, (hw.g hA g⁻¹).mono (by linarith) ?_, ?_⟩
    · linarith [hL.abs_add_pow_le (show 17 < 138 by omega) (show 137 < 138 by omega)]
    · have back : prime_power_lift_condition_reindex g⁻¹ V' = V := funext fun ω => congrArg V (g.1.symm_apply_apply ω)
      simpa only [back] using lift.g h_loc_1912 h_loc_21717 g⁻¹
  refine ⟨?_, key⟩
  have : NeZero (s.hom_100 n 10 k) := ⟨by have := s.two_le_homogeneous_vanishing_bound n 10 k; omega⟩
  have h_loc_15316 := (w_arith.Pri_100.eventually_iff_affine_relations.1 (w_arith.Pri_100.geometric_bound_of_generators (C₀ := 10) n le_rfl)) s
      ok k 0 val_151
  obtain ⟨u, hu, lift⟩ := key _ h_loc_15316 fun ω => by
    have := ZMod.val_lt (exists_geometric_bound_of_generators (s.hom_100 n 10 k) 0 ω)
    rw [exists_uniform_adjoint_residual_bound, abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  choose E₀ h_loc_16118 using w_arith.Pri_100.eventually_iff_affine_relations.1 w_arith.Pri_100.exists_prime_power_residue_map s ok h_loc_15316
  have eventually_distance_bound_of_rationality := hcop 𝒮 u _ _ (fun p => (Y p).up n (E₀ p)) hu h3 (by linarith)
  refine (lift.eve_100 eventually_distance_bound_of_rationality).mono (by linarith) fun p hp E hE => ?_
  obtain ⟨h_loc_22855, -⟩ := finite_residue_set_condition.residue_error_measure_bound hj (h_loc_16118 p)
  obtain ⟨g, rfl⟩ := conj' h_loc_22855.1 hE.1 fun c => (h_loc_22855.2 c).trans (hE.2 c).symm
  rw [← (hY p).1 g _ h_loc_22855, (kernel_projector_smul g _).1]
  have := hp.1 _ (h_loc_16118 p)
  have := hp.2
  linarith

end w_arith.E.PrimePowerResidues

end

end
