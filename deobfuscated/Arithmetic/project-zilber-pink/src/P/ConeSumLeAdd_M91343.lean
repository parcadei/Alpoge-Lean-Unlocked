module

public import P.GaloisApproximationFamily_M41934
public import P.QuotientRemainderUnique_M87031
public import P.BoundedFamilyComparison_M48861
public import P.ProfileComparisonSelfLe_M45505
public import P.EntropyLeLogCardOfLoc_M03106

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis ModularSum

variable {w : FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → ValuativeRankOneBounds g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.InvariantPairApproximation sc (q α) (S α).concatenate_intervals} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

def lift_galois_coordinates (ST : GaloisApproximationFamily w sc g S hi q J P s cS) (V₀ : characteristic_locus → ∀ _ : σ, ZMod (ST.h ^ 2))
    (H : characteristic_locus → ∀ _ : σ, ZMod ST.h) (L : characteristic_locus → ∀ α, ZMod (ST.D α)) : characteristic_locus → ∀ α, ZMod (ST.D α * ST.h ^ 2) :=
  fun ω α => (((V₀ ω α + (((H ω α).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α + (L ω α).val : ℕ) :
    ZMod (ST.D α * ST.h ^ 2))

def galois_family_element (ST : GaloisApproximationFamily w sc g S hi q J P s cS) (s₀ : ℝ≥0) (G : characteristic_locus → ST.invariant_pair_family) : w.A.M.F :=
  (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂
      w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal)
        (fun α ω => lift_galois_coordinates ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α)) ⊞₂
    s₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction G

def paired_sum_scale (ST : GaloisApproximationFamily w sc g S hi q J P s cS) : ℝ :=
  exists_uniform_approximation_exponent (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.ultrascale.τ) ST.ultrascale.T

private theorem cone_sum_le_add {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (x y : X) :
    isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have h := dist_translate_scaled_sum x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

private theorem residue_family_compatibility (ST : GaloisApproximationFamily w sc g S hi q J P s cS) {G : characteristic_locus → ST.invariant_pair_family} (hG : siegel_uniformization_1 G) :
    (siegel_uniformization_1 fun ω α => (G ω).1 α) ∧
      siegel_uniformization_1 fun ω α => lift_galois_coordinates ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α := by
  let f : ST.invariant_pair_family → (∀ α, ZMod (ST.exponents α)) × ((∀ α, ZMod (ST.D α * ST.h ^ 2)) × (∀ _ : σ, ZMod ST.h)) :=
    fun p => (p.1, fun α => (((p.2.1 α + (((p.2.2.1 α).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α +
      (p.2.2.2 α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)), p.2.2.1)
  have hfb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hu, hy, h_loc_12741⟩ := he
      subst hu h_loc_12741
      have key : ∀ α, v α = v' α ∧ l α = l' α := by
        intro α
        have e1 := congrFun hy α
        have hD : 0 < ST.D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have hlt : ∀ (a : ZMod (ST.h ^ 2)) (b : ZMod (ST.D α)), a.val * ST.D α + b.val < ST.D α * ST.h ^ 2 := by
          intro a b
          have h1 : (a.val + 1) * ST.D α ≤ ST.h ^ 2 * ST.D α := Nat.mul_le_mul_right _ a.val_lt
          have h2 := b.val_lt
          nlinarith
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at e1
        have height_ratio_le := congrArg (· / ST.D α) e1
        have orbit_height := congrArg (· % ST.D α) e1
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l α).val_lt, zero_add,
          Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l' α).val_lt, zero_add] at height_ratio_le
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l α).val_lt,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l' α).val_lt] at orbit_height
        have wed_100 := ZMod.val_injective _ height_ratio_le
        exact ⟨add_right_cancel wed_100, ZMod.val_injective _ orbit_height⟩
      exact Prod.ext rfl (Prod.ext (funext fun α => (key α).1) (Prod.ext rfl (funext fun α => (key α).2)))
    · simp only [GaloisApproximationFamily.invariant_pair_family, Fintype.card_prod, Fintype.card_pi, ZMod.card]
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  have hf := FiniteMeasureModels.siegel_uniformization_comp_equiv hG (Equiv.ofBijective f hfb)
  exact ⟨FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hf, FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.uniformization_right hf)⟩

private theorem profile_comparison_transfer {sc₁ : RationalUltrascale} {qq : σ → ℕ} [∀ α, NeZero (qq α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (theta_pair_condition : ∀ α, w.InvariantPairApproximation sc₁ (qq α) (a α)) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀) {z : ℝ}
    (hg : ∀ α, profile_comparison sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T ≤ 2 * z) (Y : ∀ α, characteristic_locus → ZMod (qq α))
    (hY : siegel_uniformization_1 fun ω α => Y α ω) : isi_100 (w.weighted_approximation_family theta_pair_condition s' Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hsq := FlatUltrafilterModel.weighted_approximation_norm_sq_le w theta_pair_condition hs hY
  have hsum : ∑ α, (profile_comparison sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ 2 * Fintype.card σ * z := by
    calc ∑ α, (profile_comparison sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ ∑ _α : σ, 2 * z :=
          Finset.sum_le_sum fun α _ => hg α
      _ = 2 * Fintype.card σ * z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : isi_100 (w.weighted_approximation_family theta_pair_condition s' Y) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) :=
    hsq.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  calc isi_100 (w.weighted_approximation_family theta_pair_condition s' Y) = √(isi_100 (w.weighted_approximation_family theta_pair_condition s' Y) ^ 2) := (Real.sqrt_sq (matrix_norm_nonneg _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

private theorem one_le_log_modulus (ST : GaloisApproximationFamily w sc g S hi q J P s cS) (α : σ) : 1 ≤ Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hP2 : (2 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.two_le
  have h_le_3732 : (1 : ℝ) ≤ ST.h := by
    have hlo_139 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    exact hlo_139.trans ST.scale_pow_le_2
  have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
  have h_loc_6554 : (100 : ℝ) ≤ sc.T ^ 41 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hq : (200 : ℝ) ≤ q α := by
    have := ST.scale_mul_degree_le α
    have height_bound_prod : (2 : ℝ) * 1 * 1 * 100 ≤ (P : ℕ) * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by gcongr
    linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private theorem rank_one_scale_comparison (ST : GaloisApproximationFamily w sc g S hi q J P s cS) (hf : ∀ α i, (S α).f i ≤ sc.n)
    (hs0 : ∀ α, 0 ≤ s α) (α : σ) (k : ℕ) :
    profile_comparison ST.ultrascale.n (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) k)
        (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) k) + 100 * ST.ultrascale.e * ST.ultrascale.T ≤
      2 * Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hspec := exists_compatible_ball_bound sc.n g P (S α) (hi α) (hf α) (hs0 α) le_rfl k
  have hn : ST.ultrascale.n = sc.n := ST.doubled_scale_spec.2.1
  have hg : profile_comparison ST.ultrascale.n (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) k)
      (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) k) ≤ Real.log (q α) := by
    calc _ ≤ ST.ultrascale.n * (g.K * g.η) := profile_comparison_self_le_2 hspec.2.1 hspec.2.2 hspec.1.1
      _ ≤ Real.log (q α) := by rw [hn, ← mul_assoc]; exact ST.scale_mul_eta_le_log_q α
  have he : 100 * ST.ultrascale.e * ST.ultrascale.T ≤ 1 := by
    rw [ST.e'', ST.doubled_scale_spec.2.2.2.2]
    have combined_bound_eq : 200 * sc.T ≤ sc.T ^ 30 := by
      have h3 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 200 ≤ sc.T ^ 2 := by nlinarith
      have h4 : 200 * sc.T ≤ sc.T ^ 2 * sc.T := by nlinarith
      have h5 : sc.T ^ 2 * sc.T = sc.T ^ 3 := by ring
      linarith
    have hpos : 0 < sc.T ^ 30 := by positivity
    rw [show 100 * (sc.T ^ 30)⁻¹ * (2 * sc.T) = 200 * sc.T / sc.T ^ 30 by field_simp; ring,
      div_le_one hpos]
    exact combined_bound_eq
  have := one_le_log_modulus ST α
  linarith

private theorem valuation_norm_le_sqrt (ST : GaloisApproximationFamily w sc g S hi q J P s cS) {z : ℝ}
    (hq : ∀ α, Real.log (q α) ≤ z) {G : characteristic_locus → ST.invariant_pair_family} (hG : Loc G) :
    isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction G) ≤ 2 * √(Fintype.card σ * z) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hcard : (Fintype.card ST.invariant_pair_family : ℝ) ≤ ∏ α, (q α : ℝ) ^ 4 := by
    simp only [GaloisApproximationFamily.invariant_pair_family, Fintype.card_prod, Fintype.card_pi, ZMod.card]
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun α _ => by positivity) fun α _ => ?_
    have h_loc_11711 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    have h_loc_6554 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have hP1 : (1 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.one_lt.le
    have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
    have log_height_linear_family : (0 : ℝ) ≤ ST.h := Nat.cast_nonneg _
    have h_loc_10578 : (0 : ℝ) ≤ ST.exponents α := Nat.cast_nonneg _
    have h_mem_2319 : (ST.exponents α : ℝ) ≤ q α := by nlinarith [ST.mul_scale_pow_le α]
    have h_diff_29 : (ST.h : ℝ) * ST.D α ≤ q α := by
      have := ST.scale_mul_degree_le α
      have hx : 0 ≤ (ST.h : ℝ) * ST.D α := by positivity
      have h1 : (ST.h : ℝ) * ST.D α ≤ (P : ℕ) * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by
        calc (ST.h : ℝ) * ST.D α = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by ring
          _ ≤ (P : ℕ) * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
          _ = _ := by ring
      linarith
    have hh : (ST.h : ℝ) ≤ q α := by nlinarith
    calc (ST.exponents α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ q α * ((q α : ℝ) ^ 2 * q α) := by
          gcongr
      _ = (q α : ℝ) ^ 4 := by ring
  have tan_101 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hH : H G ≤ 4 * (Fintype.card σ * z) := by
    calc H G ≤ Real.log (Fintype.card ST.invariant_pair_family) := entropy_le_log_card_of_loc hG
      _ ≤ Real.log (∏ α, (q α : ℝ) ^ 4) :=
          Real.log_le_log (by exact_mod_cast Fintype.card_pos) hcard
      _ = ∑ α, 4 * Real.log (q α) := by
          rw [Real.log_prod fun α _ => (pow_pos (tan_101 α) 4).ne']
          simp [Real.log_pow]
      _ ≤ ∑ _α : σ, 4 * z := Finset.sum_le_sum fun α _ => by linarith [hq α]
      _ = 4 * (Fintype.card σ * z) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction G) ^ 2 ≤ 4 * (Fintype.card σ * z) := by rw [local_value_sq_eq hG]; exact hH
  calc isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction G) = √(isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction G) ^ 2) := (Real.sqrt_sq (matrix_norm_nonneg _)).symm
    _ ≤ √(4 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = 2 * √(Fintype.card σ * z) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem galois_encoding_card_bound {z : ℝ} {v : σ → ℕ} [∀ α, NeZero (v α)] (hq : ∀ α, Real.log (q α) ≤ z)
    (wed_100 : ∀ α, Real.log (v α) ≤ z) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀) (A : DenseRationalPlaceSystem)
    {Γ : σ → Type} (F : ∀ α, ZMod (q α) × Fin (v α) → Γ α) (X : characteristic_locus → ∀ α, ZMod (q α))
    (Rx : characteristic_locus → ∀ α, Fin (v α)) (hU : siegel_uniformization_1 (exi_114 X Rx)) :
    isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun α => s' α • witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => F α (X ω α, Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) := by
  let Z : ∀ α, characteristic_locus → ZMod (q α) × Fin (v α) := fun α ω => (X ω α, Rx ω α)
  let e : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) ≃ (∀ α, ZMod (q α) × Fin (v α)) :=
    { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h_loc_8499 : siegel_uniformization_1 fun ω α => Z α ω := FiniteMeasureModels.siegel_uniformization_comp_equiv hU e
  have hI : joint_observable_condition Z := (joint_iff_marginals_and_independence.mp h_loc_8499).2
  have hL : ∀ α, Loc (Z α) := fun α => ((joint_iff_marginals_and_independence.mp h_loc_8499).1 α).1
  have h_loc_24996 : ∀ α, observable_relation (fun ω => F α (X ω α, Rx ω α)) (Z α) := fun α ω ω' h => by
    simp only [Z] at h
    dsimp only
    rw [h]
  have h_le_8086 : ∀ α, Loc (fun ω => F α (X ω α, Rx ω α)) := fun α => Loc.smooth_curve_pair_function (hL α) (h_loc_24996 α)
  have hc : ∀ α, (s' α • witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => F α (X ω α, Rx ω α))).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      bou_100 (Z α) (s' α • witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => F α (X ω α, Rx ω α))) := fun α => by
    have hm : (witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => F α (X ω α, Rx ω α))).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
      (A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local (h_le_8086 α))).1
    exact ⟨by rw [Mri_100.residue_weight_eq_succ, hm, mul_zero], (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ ((bounded_parameter_set_of_loc (h_le_8086 α)).mono (h_loc_24996 α))⟩
  obtain ⟨-, hn, -⟩ := filtration_estimate_of_indep hI hc hc
  have hper : ∀ α, isi_100 (s' α • witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * z) := by
    intro α
    have hle_101 : H (fun ω => F α (X ω α, Rx ω α)) ≤ H (Z α) := entropy_le_of_observable (hL α) (h_loc_24996 α)
    have hle_122 : H (Z α) ≤ Real.log (Fintype.card (ZMod (q α) × Fin (v α))) := entropy_le_log_card_of_loc (hL α)
    have tan_101 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have height_cons_one_le_sum : (0 : ℝ) < v α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))
    have nor_101 : Real.log (Fintype.card (ZMod (q α) × Fin (v α))) = Real.log (q α) + Real.log (v α) := by
      rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, Nat.cast_mul, Real.log_mul tan_101.ne' height_cons_one_le_sum.ne']
    have hs1 : (s' α : ℝ) ≤ s₀ := by exact_mod_cast hs α
    have det_eq_weight_two_minor : (s' α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ (s' α).2 hs1 2
    have h_loc_9833 : isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ 2 * z := by
      rw [local_value_sq_eq (h_le_8086 α)]; linarith [hq α, wed_100 α]
    rw [gauss_valuation_smul, mul_pow]
    have h0 : 0 ≤ isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => F α (X ω α, Rx ω α))) ^ 2 := sq_nonneg _
    calc (s' α : ℝ) ^ 2 * isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => F α (X ω α, Rx ω α))) ^ 2
        ≤ (s₀ : ℝ) ^ 2 * isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => F α (X ω α, Rx ω α))) ^ 2 :=
          mul_le_mul_of_nonneg_right det_eq_weight_two_minor h0
      _ ≤ (s₀ : ℝ) ^ 2 * (2 * z) := mul_le_mul_of_nonneg_left h_loc_9833 (sq_nonneg _)
  have h2 : isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun α => s' α • witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤
      (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) := by
    rw [hn]
    calc _ ≤ ∑ _α : σ, (s₀ : ℝ) ^ 2 * (2 * z) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc _ = √(isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun α => s' α • witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => F α (X ω α, Rx ω α))) ^ 2) :=
        (Real.sqrt_sq (matrix_norm_nonneg _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

theorem galois_family_polar_and_bounded (ST : GaloisApproximationFamily w sc g S hi q J P s cS) (s₀ : ℝ≥0) :
    Eqv (galois_family_element ST s₀) ∧ ∀ G : characteristic_locus → ST.invariant_pair_family, siegel_uniformization_1 G → (galois_family_element ST s₀ G).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 G (galois_family_element ST s₀ G) := by
  refine ⟨fun transfer_invariant_valuation_predicate G hG => ?_, fun G hG => ?_⟩
  · obtain ⟨hu, hy⟩ := residue_family_compatibility ST hG
    have e1 := FlatUltrafilterModel.weighted_approximation_coordinates w ST.MatrixParameterBounds (fun α => (s α).toNNReal) transfer_invariant_valuation_predicate (fun ω α => (G ω).1 α) hu
    have e2 := FlatUltrafilterModel.weighted_approximation_coordinates w ST.local_section_transform (fun α => (s α).toNNReal) transfer_invariant_valuation_predicate
      (fun ω α => lift_galois_coordinates ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
    simp only at e1 e2
    unfold galois_family_element
    rw [smul_box_add, smul_box_add, smul_comm transfer_invariant_valuation_predicate s₀, smul_local_observable transfer_invariant_valuation_predicate hG.1, e1, e2]
    rfl
  · obtain ⟨hu, hy⟩ := residue_family_compatibility ST hG
    refine ⟨?_, ?_⟩
    · unfold galois_family_element
      have hm : (witt_lift_matrix_condition w.A.toNormalizedMeasureAction G).mul_volume_ball_le_lintegral_of_circle_average = 0 := (w.A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local hG.1)).1
      rw [Mri_100.filtration_sum_projection, Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, FlatUltrafilterModel.invariant_approximation_mem_polar_cone w _ _ hu, FlatUltrafilterModel.invariant_approximation_mem_polar_cone w _ _ hy, hm]
      simp
    · unfold galois_family_element
      have h1 : bou_100 G (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) fun α ω => (G ω).1 α) :=
        (FlatUltrafilterModel.bounded_parameters_of_uniformization w ST.MatrixParameterBounds _ hu).mono fun ω ω' h => by dsimp only; rw [h]
      have h2 : bou_100 G (w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) fun α ω =>
          lift_galois_coordinates ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) :=
        (FlatUltrafilterModel.bounded_parameters_of_uniformization w ST.local_section_transform _ hy).mono fun ω ω' h => by simp only [lift_galois_coordinates, h]
      have h3 : bou_100 G (s₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction G) := (box_cone_and_is_closed_of_bounded_parameters G).1.smul _ _ (bounded_parameter_set_of_loc hG.1)
      exact (box_cone_and_is_closed_of_bounded_parameters G).1.box _ ((box_cone_and_is_closed_of_bounded_parameters G).1.box _ h1 _ h2) _ h3

theorem galois_scale_weight_estimate (ST : GaloisApproximationFamily w sc g S hi q J P s cS)
    (h_arg_7052 : ∀ α, (S α).rooted_direction_relation (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_loc_25102 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (X : ∀ α, characteristic_locus → ZMod (q α)) (hX : siegel_uniformization_1 fun ω α => X α ω) :
    isi_100 (w.invariant_approximation_element J X) ≤ 3 * sc.T := by
  have hI : joint_observable_condition X := (joint_iff_marginals_and_independence.mp hX).2
  have hc : ∀ α, ((J α).Y (X α)).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ bou_100 (X α) ((J α).Y (X α)) := fun α =>
    ⟨(J α).mean (X α) ((joint_iff_marginals_and_independence.mp hX).1 α), (J α).fix (X α) ((joint_iff_marginals_and_independence.mp hX).1 α)⟩
  obtain ⟨-, hn, -⟩ := filtration_estimate_of_indep hI hc hc
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hsq : isi_100 (w.invariant_approximation_element J X) ^ 2 ≤ (3 * sc.T) ^ 2 := by
    unfold FlatUltrafilterModel.invariant_approximation_element
    rw [hn]
    calc ∑ α, isi_100 ((J α).Y (X α)) ^ 2 ≤ ∑ _α : σ, 4 * sc.T := by
          refine Finset.sum_le_sum fun α _ => ?_
          have h := FlatUltrafilterModel.InvariantPairApproximation.exists_uniform_weight_power_bound w (J α) ((joint_iff_marginals_and_independence.mp hX).1 α)
          have h0 := matrix_norm_nonneg ((J α).Y (X α))
          have h4 : (2 * √sc.T) ^ 2 = 4 * sc.T := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
          nlinarith
      _ = Fintype.card σ * (4 * sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (4 * sc.T) := by gcongr
      _ ≤ (3 * sc.T) ^ 2 := by nlinarith
  have h0 := matrix_norm_nonneg (w.invariant_approximation_element J X)
  nlinarith

theorem scale_separation_estimate_1 (ST : GaloisApproximationFamily w sc g S hi q J P s cS)
    (h_arg_7052 : ∀ α, (S α).rooted_direction_relation (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_loc_25102 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (U : ∀ α, characteristic_locus → ZMod (ST.exponents α)) (hU : siegel_uniformization_1 fun ω α => U α ω)
    (Y : ∀ α, characteristic_locus → ZMod (ST.D α * ST.h ^ 2)) (hY : siegel_uniformization_1 fun ω α => Y α ω) :
    isi_100 (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) U) ≤ s₀ * √(2 * Fintype.card σ * z) ∧
      isi_100 (w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hβ := g.beta_condition
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | ⟨h1, -⟩
    · rw [h]
    · exact le_trans (by positivity) h1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hg : ∀ α (k : ℕ), profile_comparison ST.ultrascale.n (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) k)
      (rank_one_scale_bound g (S α) (hi α) (s α) P (s α) k) + 100 * ST.ultrascale.e * ST.ultrascale.T ≤ 2 * z := fun α k =>
    (rank_one_scale_comparison ST hf hs0 α k).trans (by linarith [hq α])
  exact ⟨profile_comparison_transfer ST.MatrixParameterBounds hs' (fun α => hg α 0) U hU, profile_comparison_transfer ST.local_section_transform hs' (fun α => hg α 1) Y hY⟩

theorem galois_approximation_family_bound_1 (ST : GaloisApproximationFamily w sc g S hi q J P s cS)
    (h_arg_7052 : ∀ α, (S α).rooted_direction_relation (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_loc_25102 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (Ω : σ → ℕ) (h_loc_5753 : ∀ α, 1 ≤ Ω α) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (wed_100 : ∀ α, Real.log (v α) ≤ z) (X : characteristic_locus → ∀ α, ZMod (q α)) (Rx : characteristic_locus → ∀ α, Fin (v α)) (G : characteristic_locus → ST.invariant_pair_family)
    (hU : siegel_uniformization_1 (exi_114 (exi_114 X Rx) G)) :
    isi_100 ((prime_power_fiber_scaling_finset_sum Finset.univ fun α => (s α).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
              (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) ⊞₂ galois_family_element ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) ∧
      isi_100 (galois_family_element ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) := by
  have hG : siegel_uniformization_1 G := FiniteMeasureModels.uniformization_right hU
  have hXR : siegel_uniformization_1 (exi_114 X Rx) := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hU
  obtain ⟨hu, hy⟩ := residue_family_compatibility ST hG
  obtain ⟨ha, hb⟩ := scale_separation_estimate_1 ST h_arg_7052 hf hP hσ hs hs₀ h_loc_25102 hq hz (fun α ω => (G ω).1 α) hu
    (fun α ω => lift_galois_coordinates ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
  have hF := valuation_norm_le_sqrt ST hq hG.1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hB := galois_encoding_card_bound hq wed_100 hs' w.A
    (fun α p => (((p.1.val : ℕ) : ZMod (P : ℕ)), p.1.val / Ω α, p.2)) X Rx hXR
  have hr0 : 0 ≤ √(Fintype.card σ * z) := Real.sqrt_nonneg _
  have h2 : √(2 * Fintype.card σ * z) = √2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num)]
  have h_le_7863 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h_loc_16773 : (0 : ℝ) ≤ s₀ := s₀.2
  have hk : (s₀ : ℝ) * √2 * √(Fintype.card σ * z) ≤ (s₀ : ℝ) * (3 / 2) * √(Fintype.card σ * z) := by
    gcongr
  have hR : isi_100 (galois_family_element ST s₀ G) ≤ 4 * s₀ * √(Fintype.card σ * z) + 2 * s₀ * √(Fintype.card σ * z) := by
    unfold galois_family_element
    have e1 := cone_sum_le_add
      (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂ w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal)
        (fun α ω => lift_galois_coordinates ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
      (s₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction G)
    have e2 := cone_sum_le_add (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α))
      (w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal)
        (fun α ω => lift_galois_coordinates ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
    rw [gauss_valuation_smul] at e1
    rw [h2] at ha hb
    have spe_100 : (s₀ : ℝ) * isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction G) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
      mul_le_mul_of_nonneg_left hF h_loc_16773
    nlinarith
  have hsr : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg h_loc_16773 hr0
  refine ⟨?_, by linarith⟩
  rw [h2] at hB
  have finite_prime_condition_of_max_valuation_diff := cone_sum_le_add (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (s α).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction
    (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) (galois_family_element ST s₀ G)
  linarith

end com_125
