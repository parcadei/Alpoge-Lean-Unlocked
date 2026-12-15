module

public import P.PowMulMemOfSpanMulLe_M84580
public import P.WeightedSequenceRelations_M40987

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.PrimeWeightedMeasure
variable {R : UltrafilterScale}

theorem eventually_residue_bound_five {ι : Type} [Fintype ι] (B : ι → ℕ) :
    ∃ (m : ℕ) (c : Fin m → ι), ∀ f : ι → ℝ, ∑ b, f (c b) = ∑ k, B k * f k := by
  let e := Fintype.equivFin (Σ k, Fin (B k))
  refine ⟨_, fun b => (e.symm b).1, fun f => ?_⟩
  rw [e.symm.sum_comp fun s => f s.1, Fintype.sum_sigma]
  simp

theorem exists_log_exp_sandwich {t v : ℝ} (ht : 0 < t) (wed_100 : 0 < v) : ∃ B : ℕ, B * v < t ∧ t ≤ B * v + v := by
  obtain ⟨B, hB⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos ht wed_100))
  have h₁ : (B : ℝ) < t / v := Nat.lt_ceil.1 (by omega)
  have h₂ := Nat.le_ceil (t / v)
  rw [hB, div_le_iff₀ wed_100] at h₂
  push_cast at h₂
  exact ⟨B, (lt_div_iff₀ wed_100).1 h₁, by linarith⟩

theorem count_condition_of_tendsto {u : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations u) := by
  refine ⟨w + 1, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one w)), UltrafilterScale.index_tendsto_at_top.eventually_gt_atTop 0] with i hi blo_104
  rw [div_lt_iff₀ blo_104] at hi
  simpa using (Real.le_exp_log (u i)).trans (Real.exp_le_exp.2 hi.le)

theorem eventually_two_le_of_log_limit {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds hw)] with i hi
  by_contra hu
  have : u i = 0 ∨ u i = 1 := by omega
  rcases this with e | e <;> simp [e] at hi

theorem affine_system_of_log_limit {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : (PadicComplexValuation.fin u).AffineRelationSystem R :=
  ⟨eventually_two_le_of_log_limit hw h, count_condition_of_tendsto h, fun _ e => nomatch e⟩

theorem tendsto_log_product_pow_div {κ : Type} (s : Finset κ) {u : κ → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i) {w : ℝ}
    (h : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) (r : ℕ) :
    Tendsto (fun i => Real.log (∏ b ∈ s, u b i ^ r : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 (∑ _b ∈ s, r * w)) := by
  refine (tendsto_finsetSum s fun b _ => (h b).const_mul (r : ℝ)).congr fun i => ?_
  rw [Nat.cast_prod, Real.log_prod fun b _ => by exact_mod_cast (pow_pos (h0 b i) r).ne', Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]

theorem submodule_preorder_of_eventually_dvd {Q Q' : ℕ → ℕ} {Z Z' : prime_residue_family} (h : R.SubmodulePreorder Q Z Z')
    (hd : ∀ᶠ i in (R.U : Filter ℕ), Q' i ∣ Q i) : R.SubmodulePreorder Q' Z Z' :=
  UltrafilterScale.admissible_error_sequence.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hd.mono fun _ hi =>
    measureReal_mono fun _ hω hc => hω (hc.of_dvd (Int.natCast_dvd_natCast.2 hi)))

theorem coprime_log_growth_estimate (d : ValuedEquivariantCone.ApproximateRootTranslations R) {m : ℕ} (c : Fin m → d.ι) {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ b with c b = k, r * w < d.t k) :
    ∃ H : Fin m → Set ProjectiveVarieties_1, UltrafilterScale.projective_family_condition H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, d.eval_sum_elim_eq_algebra_map_mul α = c b → R.SubmodulePreorder (fun i => u b i ^ r) (d.Z α) (g • d.Z α) := by
  refine UltrafilterScale.eventually_pairwise_coprime (fun α => (d.finite_index_condition_3 (d.eval_sum_elim_eq_algebra_map_mul α)).1 ⟨α, rfl⟩) d.eval_sum_elim_eq_algebra_map_mul c (fun b i => u b i ^ r) ?_
    (d.eventually_norm_sub_fderiv_le_second_variable (fun k i => ∏ b with c b = k, u b i ^ r) (fun k i => ?_) fun k => ?_)
  · filter_upwards [eventually_all.2 fun b => eventually_two_le_of_log_limit hw (hu b)] with i hi
    exact ⟨fun b => (hi b).trans (Nat.le_self_pow hr.ne' _), fun b b' h => Nat.Coprime.pow r r (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) r
  · have comparison_value := tendsto_log_product_pow_div (Finset.univ.filter fun b => c b = k) h0 hu r
    exact ⟨count_condition_of_tendsto comparison_value, (UltrafilterScale.padic_limit_eq_of_congruent comparison_value).trans_lt (ht k)⟩

theorem cone_condition_of_prime_windows (W : EquivariantCone R) {𝔖 : Set (ℕ → ℝ)} {Ps : ℕ → Finset ℕ} (h_mem_156 : ∀ i, Ps i ⊆ R.exists_group_factorization i)
    (hlo_168 : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.Num_100 𝔖 P)
    (ok : (PadicComplexValuation.fin fun i => ∏ P ∈ Ps i, P).AffineRelationSystem R) {σ : Type} [Fintype σ] (hσ : Fintype.card σ ≤ 2)
    {z : σ → ℕ → ℝ} (hz : ∀ α, EquivariantCone.Tow_100 R 𝔖 (z α) ∧ 0 < R.hom_100 (z α)) {Z : σ → prime_residue_family} (h : R.prime_residue_bounds Z z)
    {r : ℕ} (hr : 0 < r) (G : Subgroup ProjectiveVarieties_1)
    (hG : ∀ g ∈ G, ∀ α, R.SubmodulePreorder (fun i => (∏ P ∈ Ps i, P) ^ r) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) ≤ prime_scale_factor R.n r * r * √W.determinant_product_equations_of_fintype := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : ProjectiveVarieties_1)⟩
  obtain ⟨p, fix, mab_100⟩ := Had_100.exists_invariant_representative (G := G)
    (W.ν (.fin fun i => ∏ P ∈ Ps i, P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) (prime_scale_factor R.n r * r * √W.determinant_product_equations_of_fintype)
    fun g => by
      rw [Subgroup.smul_def, ← W.map_smul_1 _ _ _ ok, W.smul_comm_1, W.smul_kernel_eq _ _ _ fun α => ⟨_, h.specialization_add_smul α⟩, dist_comm]
      refine W.valuation_dist_of_prime_selection Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (h_mem_156 i hP)).2) ok fun P hP => ?_
      refine W.prime_power_tower_estimate (hP.mono fun i hi => h_mem_156 i hi) (hlo_168 P hP) hσ hz h (h.smul g) hr fun α => ?_
      exact submodule_preorder_of_eventually_dvd (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) r)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, mab_100⟩

end Ari_102.number_field_zeta_condition.PrimeWeightedMeasure
