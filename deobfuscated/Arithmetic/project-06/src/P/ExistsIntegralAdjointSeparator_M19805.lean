module

public import P.ConeConditionOfPrimeWindows_M06444

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.PrimeWeightedMeasure
variable {R : UltrafilterScale} {a b c : ℕ → ℕ}

noncomputable def exists_integral_adjoint_separator (W : ValuedEquivariantCone R a b c) (d : ValuedEquivariantCone.ApproximateRootTranslations R) (k : d.ι) : W.X :=
  W.K (fun α : {α // d.eval_sum_elim_eq_algebra_map_mul α = k} => d.Z α) fun p => top R.n 1 p.2

def large_degree_power_bounds (d : ValuedEquivariantCone.ApproximateRootTranslations R) : Set (ℕ → ℝ) :=
  Set.range fun p : d.σ × ℕ => fun i => d.z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem approximate_translation_weight_bound (W : ValuedEquivariantCone R a b c) (d : ValuedEquivariantCone.ApproximateRootTranslations R) {N : ℕ → ℕ} (hN : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations N))
    (lie_103 : ∀ i, 0 < N i) {m : ℕ} (l : Fin m → d.ι) {w : ℝ} (hw : 0 < w) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ β with l β = k, r * w < d.t k) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (PadicComplexValuation.fin (u β)).AffineRelationSystem R ∧ (PadicComplexValuation.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∀ β i, Nat.Coprime (u β i) (N i)) ∧
      (∃ H : Fin m → Set ProjectiveVarieties_1, UltrafilterScale.projective_family_condition H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • exists_integral_adjoint_separator W d (l β))) ≤ prime_scale_factor R.n r * r * √W.toEquivariantCone.determinant_product_equations_of_fintype := by
  obtain ⟨𝒢, h_mem_156, h_loc_22551, hlo_168⟩ := W.good (large_degree_power_bounds d) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, hoff, h_loc_16958⟩ := R.exists_finite_index_families 𝒢 h_mem_156 h_loc_22551 N hN lie_103 m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (h_mem_156 i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, h_loc_24305⟩ := coprime_log_growth_estimate d l (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw h_loc_16958 hcop hr ht
  have point := fun β => (hH.exists_subgroup_of_finite_family β).elim fun G hG => (cone_condition_of_prime_windows W.toEquivariantCone (𝔖 := large_degree_power_bounds d)
    (fun i => (hPs β i).trans (h_mem_156 i)) (fun P hP => hlo_168 P (hP.mono fun i hi => hPs β i hi))
    (affine_system_of_log_limit hw (h_loc_16958 β)) ((Fintype.card_subtype _).trans_le (d.card (l β)))
    (fun α => ⟨fun k => ⟨(α, k), rfl⟩, d.homogeneous_vanishing_bound_pos α⟩) (d.finite_index_condition_3 (l β)) hr G
    fun g hg α => h_loc_24305 β g (hG ▸ hg) α α.2).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix mab_100 using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨affine_system_of_log_limit hw (h_loc_16958 β), UltrafilterScale.padic_limit_eq_of_congruent (h_loc_16958 β)⟩, hcop,
    fun β i => ?_, fun β i => ?_, ⟨H, hH, fix⟩, mab_100⟩
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
      fun P hP => (prime β i P hP).squarefree
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)
  · exact Nat.Coprime.prod_left fun P hP => (prime β i P hP).coprime_iff_not_dvd.2 (hoff β i P hP)

theorem modular_entry_lower_bound (W : EquivariantCone R) {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (mab_100 : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * matrix_family_bilinear_form x ω - isi_100 x * e ≤ W.modular_matrix_entry 𝔭 x p := by
  have h₁ := W.pairing_le_busemann 𝔭 x (r • ω) h
  have h₂ := W.two_point_difference_le_dist_product h x (W.ν 𝔭 (r • ω)) p
  have h₃ := mul_le_mul_of_nonneg_left mab_100 (dist_nonneg : 0 ≤ isi_100 x)
  rw [MetricConeWithPairing.bilinear_form_smul_right] at h₁
  rw [dist_comm] at h₂
  linarith

theorem dist_to_origin_le (W : EquivariantCone R) {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (mab_100 : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * isi_100 ω + e := by
  have h₁ := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.dist_origin 𝔭 _ h, MetricConeWithPairing.gauss_valuation_smul] at h₁
  linarith

theorem bilinear_form_le_weighted_sum (W : ValuedEquivariantCone R a b c) (d : ValuedEquivariantCone.ApproximateRootTranslations R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) :
    W.CompatibleLieEmbedding d x - v * (∑ k, isi_100 (exists_integral_adjoint_separator W d k)) * isi_100 x ≤ ∑ k, s k * matrix_family_bilinear_form x (exists_integral_adjoint_separator W d k) := by
  rw [ValuedEquivariantCone.CompatibleLieEmbedding, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := mul_le_mul (hs k) (MetricConeWithPairing.abs_bilinear_form_le_1 x (exists_integral_adjoint_separator W d k)) (abs_nonneg _) ((abs_nonneg _).trans (hs k))
  rw [← abs_mul] at h
  have := (le_abs_self _).trans h
  unfold exists_integral_adjoint_separator at this ⊢
  linarith

theorem theta_series_specialization (W : ValuedEquivariantCone R a b c) (d : ValuedEquivariantCone.ApproximateRootTranslations R) {N : ℕ → ℕ} (hN : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations N))
    (lie_103 : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (wed_100 : 0 < v) :
    ∃ τ : W.toEquivariantCone.LocalDivisorSpaces, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, isi_100 (exists_integral_adjoint_separator W d k) + prime_scale_factor R.n r * √W.toEquivariantCone.determinant_product_equations_of_fintype) ∧
      ∀ x, W.CompatibleLieEmbedding d x - (v * ∑ k, isi_100 (exists_integral_adjoint_separator W d k) + (∑ k, d.t k) * (prime_scale_factor R.n r * √W.toEquivariantCone.determinant_product_equations_of_fintype)) * isi_100 x ≤
        τ.local_exponent_sum_sub_correction x := by
  choose B hB hB' using fun k => exists_log_exp_sandwich (d.prime_measure_estimate_pos k) wed_100
  obtain ⟨m, l, hl⟩ := eventually_residue_bound_five B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hrw : r * (v / r) = v := mul_div_cancel₀ v hr'.ne'
  have fibre : ∀ k, ∑ β with l β = k, r * (v / r) < d.t k := fun k => by
    rw [hrw, Finset.sum_filter, hl fun k' => if k' = k then v else 0]
    simpa using hB k
  obtain ⟨u, pt, ok, eventually_distance_bound_of_rationality, weierstrass_pole_criterion, off, fixed, mab_100⟩ := approximate_translation_weight_bound W d hN lie_103 l (div_pos wed_100 hr') hr fibre
  set e := prime_scale_factor R.n r * √W.toEquivariantCone.determinant_product_equations_of_fintype with he
  have he0 : 0 ≤ e := by
    rw [he, prime_scale_factor]
    positivity
  have valuation_aeval_lt_one_iff_specialize : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • exists_integral_adjoint_separator W d (l β))) ≤ r * e := fun β =>
    (mab_100 β).trans_eq (by rw [he]; ring)
  have count : m * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
    exact this.trans_le (Finset.sum_le_sum fun k _ => (hB k).le)
  have depth_mul_dist_le : ∀ β, (PadicComplexValuation.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (∑ k, isi_100 (exists_integral_adjoint_separator W d k) + e) := fun β => by
    have h₁ := dist_to_origin_le W.toEquivariantCone (ok β).1 _ _ (valuation_aeval_lt_one_iff_specialize β)
    have h₂ : isi_100 (exists_integral_adjoint_separator W d (l β)) ≤ ∑ k, isi_100 (exists_integral_adjoint_separator W d k) :=
      Finset.single_le_sum (f := fun k => isi_100 (exists_integral_adjoint_separator W d k)) (fun _ _ => dist_nonneg) (Finset.mem_univ _)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans ?_) wed_100.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
    gcongr
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => eventually_distance_bound_of_rationality i h, weierstrass_pole_criterion, fixed, _, depth_mul_dist_le⟩,
    off, count, rfl, fun x => ?_⟩
  have one : ∀ β, v * matrix_family_bilinear_form x (exists_integral_adjoint_separator W d (l β)) - v * (e * isi_100 x) ≤ (PadicComplexValuation.fin (u β)).depth R * W.modular_matrix_entry _ x (pt β) :=
    fun β => by
      rw [(ok β).2]
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (modular_entry_lower_bound W.toEquivariantCone (ok β).1 x _ _ (valuation_aeval_lt_one_iff_specialize β)) (div_pos wed_100 hr').le)
      rw [NNReal.coe_natCast]
      field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_sub_distrib, hl fun k => v * matrix_family_bilinear_form x (exists_integral_adjoint_separator W d k), Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← mul_assoc] at total
  have round := bilinear_form_le_weighted_sum W d (s := fun k => B k * v) (v := v)
    (fun k => abs_le.2 ⟨by linarith [hB k], by linarith [hB' k]⟩) x
  have tail := mul_le_mul_of_nonneg_right count (mul_nonneg he0 (dist_nonneg : 0 ≤ isi_100 x))
  simp only [mul_assoc] at round total tail
  refine le_trans ?_ total
  linarith

end Ari_102.number_field_zeta_condition.PrimeWeightedMeasure
