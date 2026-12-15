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
  classical
  obtain ⟨𝒢, h𝒢, h_loc_22551, hlo_168⟩ := W.good (large_degree_power_bounds d) (Set.countable_range _)
  obtain ⟨Ps, hsub, hdisj, hN', h_loc_16958⟩ := R.exists_finite_index_families 𝒢 h𝒢 h_loc_22551 N hN lie_103 m hw
  have h_mem_156 : ∀ β i, Ps β i ⊆ R.exists_group_factorization i := fun β i => (hsub β i).trans (h𝒢 i)
  have hprime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (h_mem_156 β i hP)).2
  set u : Fin m → ℕ → ℕ := fun β i => ∏ P ∈ Ps β i, P
  have mem_sup_of_positive_height : ∀ β i, 0 < u β i := fun β i => Finset.prod_pos fun P hP => (hprime β i P hP).pos
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i) := fun i β β' eva_108 =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun Q hQ =>
      (Nat.coprime_primes (hprime β i P hP) (hprime β' i Q hQ)).2 fun hPQ =>
        Finset.disjoint_left.1 (hdisj i eva_108) hP (hPQ ▸ hQ)
  obtain ⟨H, hH, h_le_267⟩ := coprime_log_growth_estimate d l mem_sup_of_positive_height hw h_loc_16958 hcop hr ht
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ β, ∃ p : W.B (.fin (u β)), (∀ g ∈ H β, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • exists_integral_adjoint_separator W d (l β))) ≤ prime_scale_factor R.n r * r * √W.toEquivariantCone.determinant_product_equations_of_fintype := by
    intro β
    obtain ⟨K, hK⟩ := hH.exists_subgroup_of_finite_family β
    have h_subset_84 : ∀ g, g ∈ K ↔ g ∈ H β := fun g => by rw [← SetLike.mem_coe, hK]
    obtain ⟨p, fix, mab_100⟩ := cone_condition_of_prime_windows W.toEquivariantCone (Ps := Ps β) (h_mem_156 β)
      (fun P hP => hlo_168 P (hP.mono fun i hi => hsub β i hi)) (affine_system_of_log_limit hw (h_loc_16958 β))
      (σ := {α // d.eval_sum_elim_eq_algebra_map_mul α = l β}) (by rw [Fintype.card_subtype]; exact d.card _)
      (fun α => ⟨fun k => ⟨(α.1, k), rfl⟩, d.homogeneous_vanishing_bound_pos α⟩) (d.finite_index_condition_3 (l β)) hr K
      fun g hg α => h_le_267 β g ((h_subset_84 g).1 hg) α α.2
    exact ⟨p, fun g hg => fix g ((h_subset_84 g).2 hg), mab_100⟩
  choose pt hfix h_loc_19040 using exists_ad_nilpotent_eigenvector_of_row_pairings
  refine ⟨u, pt, fun β => ⟨affine_system_of_log_limit hw (h_loc_16958 β), UltrafilterScale.padic_limit_eq_of_congruent (h_loc_16958 β)⟩, hcop, fun β i => ?_,
    fun β i => Nat.Coprime.prod_left fun P hP =>
      (Nat.Prime.coprime_iff_not_dvd (hprime β i P hP)).2 (hN' β i P hP),
    ⟨H, hH, hfix⟩, h_loc_19040⟩
  exact Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP Q hQ eva_108 =>
    Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hprime β i P hP) (hprime β i Q hQ)).2 eva_108))
    fun P hP => (hprime β i P hP).squarefree

theorem modular_entry_lower_bound (W : EquivariantCone R) {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (mab_100 : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * matrix_family_bilinear_form x ω - isi_100 x * e ≤ W.modular_matrix_entry 𝔭 x p := by
  have hb := W.pairing_le_busemann 𝔭 x (r • ω) h
  have hl := W.two_point_difference_le_dist_product h x (W.ν 𝔭 (r • ω)) p
  rw [MetricConeWithPairing.bilinear_form_smul_right] at hb
  rw [dist_comm] at hl
  nlinarith [mul_le_mul_of_nonneg_left mab_100 (show 0 ≤ isi_100 x from dist_nonneg)]

theorem dist_to_origin_le (W : EquivariantCone R) {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (mab_100 : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * isi_100 ω + e := by
  have ht := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.dist_origin 𝔭 (r • ω) h, MetricConeWithPairing.gauss_valuation_smul] at ht
  linarith

theorem bilinear_form_le_weighted_sum (W : ValuedEquivariantCone R a b c) (d : ValuedEquivariantCone.ApproximateRootTranslations R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) :
    W.CompatibleLieEmbedding d x - v * (∑ k, isi_100 (exists_integral_adjoint_separator W d k)) * isi_100 x ≤ ∑ k, s k * matrix_family_bilinear_form x (exists_integral_adjoint_separator W d k) := by
  have key : ∀ k, d.t k * matrix_family_bilinear_form x (exists_integral_adjoint_separator W d k) - v * isi_100 (exists_integral_adjoint_separator W d k) * isi_100 x ≤ s k * matrix_family_bilinear_form x (exists_integral_adjoint_separator W d k) := fun k => by
    have h1 := (le_abs_self ((d.t k - s k) * matrix_family_bilinear_form x (exists_integral_adjoint_separator W d k))).trans_eq (abs_mul _ _)
    have h2 := mul_le_mul (hs k) ((MetricConeWithPairing.abs_bilinear_form_le_1 x (exists_integral_adjoint_separator W d k)).trans_eq (mul_comm _ _)) (abs_nonneg _)
      ((abs_nonneg _).trans (hs k))
    nlinarith
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => key k
  rw [Finset.sum_sub_distrib] at this
  simpa [ValuedEquivariantCone.CompatibleLieEmbedding, exists_integral_adjoint_separator, Finset.sum_mul, Finset.mul_sum, mul_assoc] using this

theorem theta_series_specialization (W : ValuedEquivariantCone R a b c) (d : ValuedEquivariantCone.ApproximateRootTranslations R) {N : ℕ → ℕ} (hN : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations N))
    (lie_103 : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (wed_100 : 0 < v) :
    ∃ τ : W.toEquivariantCone.LocalDivisorSpaces, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, isi_100 (exists_integral_adjoint_separator W d k) + prime_scale_factor R.n r * √W.toEquivariantCone.determinant_product_equations_of_fintype) ∧
      ∀ x, W.CompatibleLieEmbedding d x - (v * ∑ k, isi_100 (exists_integral_adjoint_separator W d k) + (∑ k, d.t k) * (prime_scale_factor R.n r * √W.toEquivariantCone.determinant_product_equations_of_fintype)) * isi_100 x ≤
        τ.local_exponent_sum_sub_correction x := by
  classical
  choose B hB using fun k => exists_log_exp_sandwich (d.prime_measure_estimate_pos k) wed_100
  obtain ⟨m, l, hl⟩ := eventually_residue_bound_five B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  set e := prime_scale_factor R.n r * √W.toEquivariantCone.determinant_product_equations_of_fintype with h_arg_13085
  have he : 0 ≤ e := by rw [h_arg_13085, prime_scale_factor]; positivity
  have ht : ∀ k, ∑ β with l β = k, (r : ℝ) * (v / r) < d.t k := fun k => by
    have := hl fun k' => if k' = k then (r : ℝ) * (v / r) else 0
    rw [Finset.sum_filter, this, mul_div_cancel₀ _ hr'.ne']
    simpa using (hB k).1
  obtain ⟨u, pt, h_loc_2816, hcop, h_loc_15561, hN', hfix, h_loc_19040⟩ := approximate_translation_weight_bound W d hN lie_103 l (div_pos wed_100 hr') hr ht
  have hm : (m : ℝ) * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [this]
    exact Finset.sum_le_sum fun k _ => (hB k).1.le
  have hω : ∀ β, isi_100 (exists_integral_adjoint_separator W d (l β)) ≤ ∑ k, isi_100 (exists_integral_adjoint_separator W d k) := fun β =>
    Finset.single_le_sum (f := fun k => isi_100 (exists_integral_adjoint_separator W d k)) (fun k _ => dist_nonneg) (Finset.mem_univ _)
  refine ⟨⟨m, u, pt, fun β => (h_loc_2816 β).1, fun β β' eva_108 => Eventually.of_forall fun i => hcop i eva_108, h_loc_15561, hfix,
      v * (∑ k, isi_100 (exists_integral_adjoint_separator W d k) + e), fun β => ?_⟩, hN', hm, rfl, fun x => ?_⟩
  ·
    have h1 := dist_to_origin_le W.toEquivariantCone (h_loc_2816 β).1 (exists_integral_adjoint_separator W d (l β)) (r : ℝ≥0) (h_loc_19040 β)
    push_cast at h1
    rw [(h_loc_2816 β).2, div_mul_eq_mul_div, div_le_iff₀ hr']
    nlinarith [mul_le_mul_of_nonneg_left h1 wed_100.le, mul_le_mul_of_nonneg_left (hω β) (mul_nonneg wed_100.le hr'.le)]
  ·
    have hx : 0 ≤ isi_100 x := dist_nonneg
    have h_loc_5629 : ∀ β, v * matrix_family_bilinear_form x (exists_integral_adjoint_separator W d (l β)) - v * e * isi_100 x ≤ (PadicComplexValuation.fin (u β)).depth R * W.modular_matrix_entry _ x (pt β) := by
      intro β
      have h := modular_entry_lower_bound W.toEquivariantCone (h_loc_2816 β).1 x (exists_integral_adjoint_separator W d (l β)) (r : ℝ≥0) (h_loc_19040 β)
      push_cast at h
      rw [(h_loc_2816 β).2, div_mul_eq_mul_div, le_div_iff₀ hr', h_arg_13085]
      nlinarith [mul_le_mul_of_nonneg_left h wed_100.le]
    have hsum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => h_loc_5629 β
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hlo_133 : ∑ β, v * matrix_family_bilinear_form x (exists_integral_adjoint_separator W d (l β)) = ∑ k, (B k * v) * matrix_family_bilinear_form x (exists_integral_adjoint_separator W d k) := by
      rw [hl fun k => v * matrix_family_bilinear_form x (exists_integral_adjoint_separator W d k)]
      exact Finset.sum_congr rfl fun k _ => by ring
    have homogeneous_pred := bilinear_form_le_weighted_sum W d (s := fun k => B k * v) (v := v)
      (fun k => abs_le.2 ⟨by linarith [(hB k).1], by linarith [(hB k).2]⟩) x
    have hmul := mul_le_mul_of_nonneg_right hm (mul_nonneg he hx)
    change _ ≤ ∑ β, (PadicComplexValuation.fin (u β)).depth R * W.modular_matrix_entry _ x (pt β)
    nlinarith [hsum, hlo_133, homogeneous_pred, hmul]

end Ari_102.number_field_zeta_condition.PrimeWeightedMeasure
