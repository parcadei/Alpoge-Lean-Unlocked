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
  have h : Tendsto (fun r => c * prime_scale_factor n r) atTop (𝓝 0) := by simpa using (prime_scale_tendsto_zero n).const_mul c
  exact ((eventually_gt_atTop 0).and (((prime_scale_tendsto_zero n).eventually_le_const one_pos).and
    (h.eventually_le_const hε))).exists

private theorem exists_small_positive_scale (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists

private theorem three_quarters_power_bound {m v T : ℝ} (hm : 0 ≤ m) (wed_100 : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add wed_100]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm wed_100.le]
  gcongr

namespace ValuedEquivariantCone
variable {R : UltrafilterScale} {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c)
set_option linter.unusedVariables false in
theorem exists_coprime_translation_family (hn : 0 < R.n) (d : ApproximateRootTranslations R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.toEquivariantCone.LocalDivisorSpaces, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.CompatibleLieEmbedding d x - ε * isi_100 x ≤ τ.local_exponent_sum_sub_correction x := by
  set T := ∑ k, d.t k
  set M := ∑ k, isi_100 (PrimeWeightedMeasure.exists_integral_adjoint_separator W d k)
  set s := √W.toEquivariantCone.determinant_product_equations_of_fintype
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨T * (M + s), fun N hN lie_103 ε hε => ?_⟩
  obtain ⟨r, hr, hr₁, hr₂⟩ := exists_uniform_cone_tests R.n (T * s) (half_pos hε)
  obtain ⟨v, wed_100, hv₁, hv₂⟩ := exists_small_positive_scale M (5 * T ^ (3 / 4 : ℝ) * (M + s)) (half_pos hε)
  obtain ⟨τ, off, count, depth_mul_dist_le, local_exponent_sum_sub_correction⟩ := PrimeWeightedMeasure.theta_series_specialization W d hN lie_103 hr wed_100
  have h_le_2573 : τ.𝔞 ≤ v * (M + s) := by
    rw [depth_mul_dist_le]
    gcongr
    exact mul_le_of_le_one_left hs hr₁
  refine ⟨τ, fun k => Eventually.of_forall (off k), ?_, ?_, fun x => le_trans ?_ (local_exponent_sum_sub_correction x)⟩
  · calc τ.bound ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (v * (M + s)) := by
          rw [EquivariantCone.LocalDivisorSpaces.bound]
          gcongr
      _ = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (M + s) := by ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (M + s) := by
          gcongr 5 * ?_ * _
          exact three_quarters_power_bound τ.m.cast_nonneg wed_100 count
      _ ≤ ε := by linarith
  · calc τ.m * τ.𝔞 ≤ τ.m * (v * (M + s)) := by gcongr
      _ = τ.m * v * (M + s) := by ring
      _ ≤ T * (M + s) := by gcongr
  · gcongr
    linarith

theorem compatible_embedding_le_degree (hn : 0 < R.n) (d : ApproximateRootTranslations R) (x : W.X) : W.CompatibleLieEmbedding d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.exists_coprime_translation_family hn d
  have hx : 0 ≤ isi_100 x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, -, bound, -, local_exponent_sum_sub_correction⟩ := hC 1 (UltrafilterScale.finite_family_count_const 1) (fun _ => one_pos) (δ / (2 * isi_100 x + 1)) (by positivity)
  have small : δ / (2 * isi_100 x + 1) * (2 * isi_100 x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.weighted_sub_le τ x, local_exponent_sum_sub_correction x, mul_le_mul_of_nonneg_right bound hx]

theorem period_isogeny_pairing_sum (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → prime_residue_family} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.locus_weight_bound (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.hom_100 (z α)) (hu : R.PeriodIsogenyData Z t) (x : W.X) :
    ∑ α, t α * matrix_family_bilinear_form x (W.toEquivariantCone.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let e : ∀ k : {α // 0 < t α}, Unit ≃ {α // id α = k} := fun k =>
    ⟨fun _ => ⟨k, rfl⟩, fun _ => (), fun _ => rfl, fun α => Subtype.ext α.2.symm⟩
  have finite_index_condition_3 : ∀ k : {α // 0 < t α}, R.prime_residue_bounds (fun α : {α // id α = k} => Z α.1) fun α => z α.1 := fun k => by
    convert UltrafilterScale.prime_residue_bounds.comp (h k) (e k).symm.toEmbedding using 2 with α α
    exacts [congrArg (fun β => Z β.1) α.2, congrArg (fun β => z β.1) α.2]
  let d : ApproximateRootTranslations R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, eval_sum_elim_eq_algebra_map_mul := id, Z := fun α => Z α, z := fun α => z α,
      t := fun α => t α, prime_measure_estimate_pos := fun k => k.2, finite_index_condition_3 := finite_index_condition_3
      card := fun k => (Finset.card_le_one.2 fun α hα β hβ =>
        (Finset.mem_filter.1 hα).2.trans (Finset.mem_filter.1 hβ).2.symm).trans one_le_two
      homogeneous_vanishing_bound_pos := fun α => α.2.trans_le (ht α).2
      eventually_norm_sub_fderiv_le_second_variable := fun Q h1 hQ => hu.comp (fun α => (h α).1 ()) (Function.Embedding.subtype _) Q h1
        (fun k => (hQ k).1) fun k => Or.inr (hQ k).2 }
  refine le_trans (le_of_eq ?_) (W.compatible_embedding_le_degree hn d x)
  rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ hα =>
    (ht α).1.lt_of_ne' (left_ne_zero_of_mul hα), Finset.sum_subtype _ (p := fun α => 0 < t α) (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← W.toEquivariantCone.invariant_family_reindex (EquivariantCone.Inv_100.invariant_siegel_family_of_specialization (finite_index_condition_3 k)) (e k)]
  rfl

theorem weighted_residue_bound_1 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, paired_integrals_eq_diagonal R.n W.κ (fun j => w (α, j)) * R.hom_100 (z α) := by
  refine le_antisymm (W.toEquivariantCone.weighted_local_contribution_bound h.specialization_add_smul h.residue_family_of_bounds w) (le_trans (le_of_eq ?_)
    (W.period_isogeny_pairing_sum hn h.specialization_add_smul (fun α => ⟨(h.2.1 α).homogeneous_vanishing_bound_nonneg.1, le_rfl⟩) h.bounded_doubled_coordinates _))
  exact Finset.sum_congr rfl fun α _ => by rw [W.toEquivariantCone.bilinear_form_eq_paired_integrals (EquivariantCone.Inv_100.invariant_siegel_family_of_specialization h), mul_comm]

theorem valuation_sequence_of_positive_depth (hn : 0 < R.n) {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) (hd : 0 < 𝔭.depth R) : W.toEquivariantCone.valuation_sequence_condition_1 𝔭 Set.univ := by
  intro σ _ Z z int_109 _
  have pro_100 := EquivariantCone.Inv_100.invariant_siegel_family_of_specialization int_109
  refine W.toEquivariantCone.prime_weight_of_degree_additive h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ t
  rw [← W.toEquivariantCone.kernel_smul pro_100, ← W.toEquivariantCone.kernel_add_eq_convolution pro_100, W.weighted_residue_bound_1 hn int_109, W.weighted_residue_bound_1 hn int_109, W.weighted_residue_bound_1 hn int_109,
    ← Finset.sum_add_distrib]
  simp only [paired_integrals_eq_diagonal, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
end ValuedEquivariantCone

end Ari_102.number_field_zeta_condition
