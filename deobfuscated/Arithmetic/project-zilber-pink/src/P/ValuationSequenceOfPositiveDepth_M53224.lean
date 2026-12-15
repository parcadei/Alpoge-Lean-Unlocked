module
public import P.PowMulMemOfSpanMulLe_M84580
public import P.WeightedSequenceRelations_M40987
import P.ExistsIntegralAdjointSeparator_M19805

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

private theorem exists_uniform_cone_tests (n : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ prime_scale_factor n r ≤ 1 ∧ c * prime_scale_factor n r ≤ ε := by
  have hc : Tendsto (fun r => c * prime_scale_factor n r) atTop (𝓝 0) := by
    simpa using (prime_scale_tendsto_zero n).const_mul c
  exact ((eventually_gt_atTop 0).and (((prime_scale_tendsto_zero n).eventually (ge_mem_nhds one_pos)).and
    (hc.eventually (ge_mem_nhds hε)))).exists

private theorem exists_small_positive_scale (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have c₁ : Continuous fun v : ℝ => v * M := continuous_id.mul continuous_const
  have c₂ : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) := c₁.tendsto' 0 0 (zero_mul M)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    c₂.tendsto' 0 0 (by rw [Real.zero_rpow (by norm_num), mul_zero])
  obtain ⟨v, wed_100, h₁, h₂⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (((h₁.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds hε)).and
      ((h₂.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds hε)))).exists
  exact ⟨v, wed_100, h₁, h₂⟩

private theorem three_quarters_power_bound {m v T : ℝ} (hm : 0 ≤ m) (wed_100 : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : m ^ (3 / 4 : ℝ) * v = (m * v) ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow hm wed_100.le, mul_assoc, ← Real.rpow_add wed_100]
    norm_num
  rw [split]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (mul_nonneg hm wed_100.le) h (by norm_num))
    (Real.rpow_nonneg wed_100.le _)

namespace ValuedEquivariantCone
variable {R : UltrafilterScale} {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c)
set_option linter.unusedVariables false in
theorem exists_coprime_translation_family (hn : 0 < R.n) (d : ApproximateRootTranslations R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.toEquivariantCone.LocalDivisorSpaces, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.CompatibleLieEmbedding d x - ε * isi_100 x ≤ τ.local_exponent_sum_sub_correction x := by
  set S := ∑ k, isi_100 (PrimeWeightedMeasure.exists_integral_adjoint_separator W d k)
  set T := ∑ k, d.t k
  set q := √W.toEquivariantCone.determinant_product_equations_of_fintype
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hT : 0 ≤ T := Finset.sum_nonneg fun k _ => (d.prime_measure_estimate_pos k).le
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  refine ⟨T * (S + q), fun N hN lie_103 ε hε => ?_⟩
  obtain ⟨r, hr, hr1, hrε⟩ := exists_uniform_cone_tests R.n (T * q) (half_pos hε)
  obtain ⟨v, wed_100, h_mem_1658, h_lt_65⟩ := exists_small_positive_scale S (5 * (S + q) * T ^ (3 / 4 : ℝ)) (half_pos hε)
  obtain ⟨τ, hcop, hm, depth_mul_dist_le, h_loc_4271⟩ := PrimeWeightedMeasure.theta_series_specialization W d hN lie_103 hr wed_100
  have he : 0 ≤ prime_scale_factor R.n r := by unfold prime_scale_factor; positivity
  have h_cont_63 : 0 ≤ (τ.m : ℝ) * v := mul_nonneg (Nat.cast_nonneg _) wed_100.le
  have h_loc_16225 : S + prime_scale_factor R.n r * q ≤ S + q := by nlinarith
  refine ⟨τ, fun k => Eventually.of_forall (hcop k), ?_, ?_, fun x => ?_⟩
  · calc τ.bound = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (S + prime_scale_factor R.n r * q) := by
          rw [EquivariantCone.LocalDivisorSpaces.bound, depth_mul_dist_le]; ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (S + q) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (three_quarters_power_bound (Nat.cast_nonneg _) wed_100 hm) (by norm_num))
            h_loc_16225 (add_nonneg hS (mul_nonneg he hq)) ?_
          exact mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hT _) (Real.rpow_nonneg wed_100.le _))
      _ = 5 * (S + q) * T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by ring
      _ ≤ ε := by linarith
  · calc (τ.m : ℝ) * τ.𝔞 = ((τ.m : ℝ) * v) * (S + prime_scale_factor R.n r * q) := by rw [depth_mul_dist_le]; ring
      _ ≤ T * (S + q) := mul_le_mul hm h_loc_16225 (add_nonneg hS (mul_nonneg he hq)) hT
  · have small : v * S + T * (prime_scale_factor R.n r * q) ≤ ε := by
      have : T * (prime_scale_factor R.n r * q) = T * q * prime_scale_factor R.n r := by ring
      linarith
    have := mul_le_mul_of_nonneg_right small (dist_nonneg : 0 ≤ isi_100 x)
    linarith [h_loc_4271 x]

theorem compatible_embedding_le_degree (hn : 0 < R.n) (d : ApproximateRootTranslations R) (x : W.X) : W.CompatibleLieEmbedding d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.exists_coprime_translation_family hn d
  have one : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations fun _ => 1) := by
    have e : algebraic_relation_of_cofinite_specializations (fun _ => 1) = fun _ => (1 : ℤ) := funext fun _ => Nat.cast_one
    rw [e]
    exact UltrafilterScale.finite_family_count_const 1
  have hx : 0 ≤ isi_100 x := dist_nonneg
  have mab_100 : ∀ ε > 0, W.CompatibleLieEmbedding d x ≤ W.D x + 2 * ε * isi_100 x := fun ε hε => by
    obtain ⟨τ, -, hb, -, hg⟩ := hC _ one (fun _ => one_pos) ε hε
    have := mul_le_mul_of_nonneg_right hb hx
    linarith [W.weighted_sub_le τ x, hg x]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hpos : 0 < 2 * isi_100 x + 1 := by linarith
  have h := mab_100 (δ / (2 * isi_100 x + 1)) (div_pos hδ hpos)
  have : 2 * (δ / (2 * isi_100 x + 1)) * isi_100 x ≤ δ := by
    rw [show 2 * (δ / (2 * isi_100 x + 1)) * isi_100 x = δ * (2 * isi_100 x) / (2 * isi_100 x + 1) by ring,
      div_le_iff₀ hpos]
    nlinarith
  linarith

theorem period_isogeny_pairing_sum (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → prime_residue_family} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.locus_weight_bound (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.hom_100 (z α)) (hu : R.PeriodIsogenyData Z t) (x : W.X) :
    ∑ α, t α * matrix_family_bilinear_form x (W.toEquivariantCone.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let d : ApproximateRootTranslations R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, eval_sum_elim_eq_algebra_map_mul := id, Z := fun α => Z α.1, z := fun α => z α.1,
      t := fun α => t α.1, prime_measure_estimate_pos := fun α => α.2,
      card := fun k => (Finset.card_le_one.2 fun a ha b hb => by simp_all).trans (by norm_num)
      finite_index_condition_3 := fun k => by
        have int_109 : (fun α : {a : {α // 0 < t α} // id a = k} => Z α.1.1) = fun _ => Z k.1 :=
          funext fun α => congrArg (fun a : {α // 0 < t α} => Z a.1) α.2
        have hz : (fun α : {a : {α // 0 < t α} // id a = k} => z α.1.1) = fun _ => z k.1 :=
          funext fun α => congrArg (fun a : {α // 0 < t α} => z a.1) α.2
        show R.prime_residue_bounds (fun α : {a // id a = k} => Z α.1.1) fun α => z α.1.1
        rw [int_109, hz]
        exact (h k.1).comp ⟨fun _ => (), fun a b _ => Subtype.ext (a.2.trans b.2.symm)⟩
      homogeneous_vanishing_bound_pos := fun α => α.2.trans_le (ht α.1).2
      eventually_norm_sub_fderiv_le_second_variable := fun Q hQ h_loc_18107 =>
        hu.comp (fun α i => (h α).1 () i) (Function.Embedding.subtype _) Q hQ (fun k => (h_loc_18107 k).1)
          fun k => Or.inr (h_loc_18107 k).2 }
  have block : ∀ k : {α // 0 < t α},
      W.K (fun α : {a // id a = k} => Z α.1.1) (fun p => top R.n 1 p.2) = W.toEquivariantCone.ζ 1 (Z k.1) := by
    intro k
    have int_109 : (fun α : {a : {α // 0 < t α} // id a = k} => Z α.1.1) = fun _ => Z k.1 :=
      funext fun α => congrArg (fun a : {α // 0 < t α} => Z a.1) α.2
    let e : {a : {α // 0 < t α} // id a = k} ≃ Unit :=
      { toFun := fun _ => (), invFun := fun _ => ⟨k, rfl⟩, left_inv := fun a => Subtype.ext a.2.symm,
        right_inv := fun _ => rfl }
    rw [int_109]
    exact W.toEquivariantCone.invariant_family_reindex (EquivariantCone.Inv_100.invariant_siegel_family_of_specialization (h k.1)) e fun p => top R.n 1 p.2
  have lam : W.CompatibleLieEmbedding d x = ∑ α, t α * matrix_family_bilinear_form x (W.toEquivariantCone.ζ 1 (Z α)) := by
    rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ eva_108 =>
      lt_of_le_of_ne (ht α).1 fun h0 => eva_108 (by rw [← h0, zero_mul]),
      Finset.sum_subtype (p := fun α => 0 < t α) _ (fun α => by simp)]
    exact Finset.sum_congr rfl fun k _ => by rw [← block k]
  exact lam ▸ W.compatible_embedding_le_degree hn d x

theorem weighted_residue_bound_1 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, paired_integrals_eq_diagonal R.n W.κ (fun j => w (α, j)) * R.hom_100 (z α) := by
  refine le_antisymm (W.toEquivariantCone.weighted_local_contribution_bound h.specialization_add_smul (EquivariantCone.Inv_100.invariant_siegel_family_of_specialization h).2 w) ?_
  have low := W.period_isogeny_pairing_sum hn h.specialization_add_smul (fun α => ⟨(h.2.1 α).homogeneous_vanishing_bound_nonneg.1, le_rfl⟩) h.bounded_doubled_coordinates (W.K Z w)
  calc ∑ α, paired_integrals_eq_diagonal R.n W.κ (fun j => w (α, j)) * R.hom_100 (z α)
      = ∑ α, R.hom_100 (z α) * matrix_family_bilinear_form (W.K Z w) (W.toEquivariantCone.ζ 1 (Z α)) := Finset.sum_congr rfl fun α _ => by
        rw [W.toEquivariantCone.bilinear_form_eq_paired_integrals (EquivariantCone.Inv_100.invariant_siegel_family_of_specialization h), mul_comm]
    _ ≤ _ := low

theorem valuation_sequence_of_positive_depth (hn : 0 < R.n) {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) (hd : 0 < 𝔭.depth R) : W.toEquivariantCone.valuation_sequence_condition_1 𝔭 Set.univ := by
  intro σ _ Z z hc _
  have hF := EquivariantCone.Inv_100.invariant_siegel_family_of_specialization hc
  refine W.toEquivariantCone.prime_weight_of_degree_additive h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ s
  rw [← W.toEquivariantCone.kernel_smul hF, ← W.toEquivariantCone.kernel_add_eq_convolution hF, W.weighted_residue_bound_1 hn hc, W.weighted_residue_bound_1 hn hc,
    W.weighted_residue_bound_1 hn hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [paired_integrals_eq_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul, add_mul,
    Finset.sum_add_distrib]
end ValuedEquivariantCone

end Ari_102.number_field_zeta_condition
