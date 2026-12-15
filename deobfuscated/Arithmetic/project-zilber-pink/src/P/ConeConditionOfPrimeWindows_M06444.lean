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
  let e := Fintype.equivFin (Σ k : ι, Fin (B k))
  refine ⟨_, fun b => (e.symm b).1, fun f => ?_⟩
  rw [e.symm.sum_comp (fun x => f x.1), Fintype.sum_sigma]
  simp

theorem exists_log_exp_sandwich {t v : ℝ} (ht : 0 < t) (wed_100 : 0 < v) : ∃ B : ℕ, B * v < t ∧ t ≤ B * v + v := by
  have hq : 0 < t / v := div_pos ht wed_100
  have h1 : 1 ≤ ⌈t / v⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hq).ne'
  refine ⟨⌈t / v⌉₊ - 1, ?_, ?_⟩ <;> push_cast [h1]
  · linarith [(lt_div_iff₀ wed_100).1 (show (⌈t / v⌉₊ : ℝ) - 1 < t / v by linarith [Nat.ceil_lt_add_one hq.le])]
  · linarith [(div_le_iff₀ wed_100).1 (Nat.le_ceil (t / v))]

theorem count_condition_of_tendsto {u : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations u) := by
  refine ⟨w + 1, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one w)), UltrafilterScale.index_tendsto_at_top.eventually_gt_atTop 0] with i hi blo_104
  rw [div_lt_iff₀ blo_104] at hi
  simpa [algebraic_relation_of_cofinite_specializations] using (Real.le_exp_log _).trans (Real.exp_le_exp.2 hi.le)

theorem eventually_two_le_of_log_limit {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds hw)] with i hi
  by_contra hlt
  obtain h' | h' : u i = 0 ∨ u i = 1 := by omega
  all_goals simp [h'] at hi

theorem affine_system_of_log_limit {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : (PadicComplexValuation.fin u).AffineRelationSystem R :=
  ⟨eventually_two_le_of_log_limit hw h, count_condition_of_tendsto h, fun _ h' => nomatch h'⟩

theorem tendsto_log_product_pow_div {κ : Type} (s : Finset κ) {u : κ → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i) {w : ℝ}
    (h : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) (r : ℕ) :
    Tendsto (fun i => Real.log (∏ b ∈ s, u b i ^ r : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 (∑ _b ∈ s, r * w)) := by
  refine (tendsto_finsetSum s fun b _ => (h b).const_mul (r : ℝ)).congr fun i => ?_
  push_cast
  rw [Real.log_prod fun b _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (h0 b i).ne'), Finset.sum_div]
  simp [Real.log_pow, mul_div_assoc]

theorem submodule_preorder_of_eventually_dvd {Q Q' : ℕ → ℕ} {Z Z' : prime_residue_family} (h : R.SubmodulePreorder Q Z Z')
    (hd : ∀ᶠ i in (R.U : Filter ℕ), Q' i ∣ Q i) : R.SubmodulePreorder Q' Z Z' := by
  refine UltrafilterScale.admissible_error_sequence.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hd] with i hi
  exact measureReal_mono fun ω hω hc => hω (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 hi) hc)

theorem coprime_log_growth_estimate (d : ValuedEquivariantCone.ApproximateRootTranslations R) {m : ℕ} (c : Fin m → d.ι) {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ b with c b = k, r * w < d.t k) :
    ∃ H : Fin m → Set ProjectiveVarieties_1, UltrafilterScale.projective_family_condition H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, d.eval_sum_elim_eq_algebra_map_mul α = c b → R.SubmodulePreorder (fun i => u b i ^ r) (d.Z α) (g • d.Z α) := by
  let Q : d.ι → ℕ → ℕ := fun k i => ∏ b with c b = k, u b i ^ r
  have h_loc_3705 : ∀ k i, 1 ≤ Q k i := fun k i =>
    Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (h0 b i).ne')
  have h_loc_16958 : ∀ k, Tendsto (fun i => Real.log (Q k i : ℕ) / R.J i) (R.U : Filter ℕ)
      (𝓝 (∑ b with c b = k, r * w)) := fun k => tendsto_log_product_pow_div _ h0 hu r
  have hunif : R.residue_family_compatible_1 d.Z fun α => Q (d.eval_sum_elim_eq_algebra_map_mul α) :=
    d.eventually_norm_sub_fderiv_le_second_variable Q h_loc_3705 fun k => ⟨count_condition_of_tendsto (h_loc_16958 k), (UltrafilterScale.padic_limit_eq_of_congruent (h_loc_16958 k)).trans_lt (ht k)⟩
  have two : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ u b i ^ r) ∧
      Pairwise fun b b' => Nat.Coprime (u b i ^ r) (u b' i ^ r) := by
    filter_upwards [Filter.eventually_all.2 fun b => eventually_two_le_of_log_limit hw (hu b)] with i hi
    exact ⟨fun b => (hi b).trans (Nat.le_self_pow hr.ne' _), fun b b' hbb' => (hcop i hbb').pow r r⟩
  exact UltrafilterScale.eventually_pairwise_coprime (fun α => ((d.finite_index_condition_3 (d.eval_sum_elim_eq_algebra_map_mul α)).1 ⟨α, rfl⟩)) d.eval_sum_elim_eq_algebra_map_mul c
    (fun b i => u b i ^ r) two hunif

theorem cone_condition_of_prime_windows (W : EquivariantCone R) {𝔖 : Set (ℕ → ℝ)} {Ps : ℕ → Finset ℕ} (h_mem_156 : ∀ i, Ps i ⊆ R.exists_group_factorization i)
    (hlo_168 : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.Num_100 𝔖 P)
    (ok : (PadicComplexValuation.fin fun i => ∏ P ∈ Ps i, P).AffineRelationSystem R) {σ : Type} [Fintype σ] (hσ : Fintype.card σ ≤ 2)
    {z : σ → ℕ → ℝ} (hz : ∀ α, EquivariantCone.Tow_100 R 𝔖 (z α) ∧ 0 < R.hom_100 (z α)) {Z : σ → prime_residue_family} (h : R.prime_residue_bounds Z z)
    {r : ℕ} (hr : 0 < r) (G : Subgroup ProjectiveVarieties_1)
    (hG : ∀ g ∈ G, ∀ α, R.SubmodulePreorder (fun i => (∏ P ∈ Ps i, P) ^ r) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) ≤ prime_scale_factor R.n r * r * √W.determinant_product_equations_of_fintype := by
  set InseparableResidueComparison : PadicComplexValuation := .fin fun i => ∏ P ∈ Ps i, P
  set e := prime_scale_factor R.n r * r * √W.determinant_product_equations_of_fintype
  set y : W.X := (r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2
  have sizes : ∀ α, ∃ z, R.locus_weight_bound (Z α) z := fun α => ⟨_, h.specialization_add_smul α⟩
  have prime : ∀ i, ∀ P ∈ Ps i, P.Prime := fun i P hP => (Finset.mem_filter.1 (h_mem_156 i hP)).2
  have move : ∀ g : G, dist (g • W.ν InseparableResidueComparison y) (W.ν InseparableResidueComparison y) ≤ e := by
    intro g
    have hg := g.2
    rw [Subgroup.smul_def, ← W.map_smul_1 _ _ _ ok, W.smul_comm_1, W.smul_kernel_eq _ _ _ sizes]
    refine W.valuation_dist_of_prime_selection Ps _ _ e prime ok fun P hP => ?_
    rw [dist_comm]
    refine W.prime_power_tower_estimate (hP.mono fun i hi => h_mem_156 i hi) (hlo_168 P hP) hσ hz h (h.smul g) hr
      fun α => submodule_preorder_of_eventually_dvd (hG g hg α) ?_
    filter_upwards [hP] with i hi
    exact pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) r
  have : IsIsometricSMul G (W.B InseparableResidueComparison) := ⟨fun g => isometry_smul (W.B InseparableResidueComparison) (g : ProjectiveVarieties_1)⟩
  obtain ⟨p, hfix, hp⟩ := Ari_102.Had_100.exists_invariant_representative (G := G) (W.ν InseparableResidueComparison y) e move
  exact ⟨p, fun g hg => hfix ⟨g, hg⟩, hp⟩

end Ari_102.number_field_zeta_condition.PrimeWeightedMeasure
