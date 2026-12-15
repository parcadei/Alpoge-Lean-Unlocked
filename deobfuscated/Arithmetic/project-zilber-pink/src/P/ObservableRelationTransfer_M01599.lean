module

public import P.TendstoOfFlatValuationTransfer_M08107

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] (D : CommonMeasureFamily W)

namespace CommonMeasureFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, measurable_bounded_on_fundamental_interval p (β α))
  {E : Option σ → characteristic_locus → ZMod p} (hE : siegel_uniformization_1 fun ω o => E o ω) {γ γ' : ℝ → ℝ≥0} (a : ℝ)

def residue_weight (β : σ → ℝ → ℝ≥0) (E : Option σ → characteristic_locus → ZMod p) (a : ℝ) (γ : ℝ → ℝ≥0) : ℝ :=
  Mri_100.filtration_pairing_integrand (D.indicator_transform_at_six γ (E none)) (D.polynomial_sum_bound β fun α => E (some α)) a

private lemma uniformization_some {E : Option σ → characteristic_locus → ZMod p}
    (hE : siegel_uniformization_1 fun ω o => E o ω) : siegel_uniformization_1 fun ω α => E (some α) ω :=
  siegel_uniformization_1.exists_integral_reindexing hE (Option.some_injective σ)

private lemma observable_relation_transfer (D : CommonMeasureFamily W)
    {β : σ → ℝ → NNReal} (hβ : ∀ α, measurable_bounded_on_fundamental_interval p (β α)) {E : Option σ → characteristic_locus → ZMod p}
    (hE : siegel_uniformization_1 fun ω o => E o ω) :
    bou_100 (fun ω o => E o ω) (D.polynomial_sum_bound β fun α => E (some α)) :=
  bou_100.mono (CommonMeasureFamily.bounded_polynomial_sum D hβ (uniformization_some hE))
    fun _ _ hω => funext fun α => congrFun hω (some α)

private lemma exists_joint_indicator_representation (D : CommonMeasureFamily W)
    {β : σ → ℝ → NNReal} (hβ : ∀ α, measurable_bounded_on_fundamental_interval p (β α)) {E : Option σ → characteristic_locus → ZMod p}
    (hE : siegel_uniformization_1 fun ω o => E o ω) {γ γ' : ℝ → NNReal} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') :
    ∃ (ν : Measure (Option (Option σ) → ℝ)) (_ : IsFiniteMeasure ν)
      (Φ : Mri_100.Flat (W.M.Sub Unit) ν) (f f' g : (Option (Option σ) → ℝ) → ℝ),
      Φ.Rep f (D.indicator_transform_at_six γ (E none)) ∧ Φ.Rep f' (D.indicator_transform_at_six γ' (E none)) ∧
        Φ.Rep g (D.polynomial_sum_bound β fun α => E (some α)) := by
  obtain ⟨ν, hν, Φ, hΦ⟩ := CommonMeasureFamily.exists_finite_measure_representation D hE
    (J := Option (Option σ))
    (fun j => j.elim none id) (fun j => j.elim γ' fun o => o.elim γ β)
    (by rintro (_ | _ | α); exacts [hγ', hγ, hβ α])
  exact ⟨ν, hν, Φ, fun ω => ω (some none), fun ω => ω none, fun ω => ∑ α, ω (some (some α)),
    hΦ (some none), hΦ none, rep_finset_sum Finset.univ fun α => hΦ (some (some α))⟩

private lemma measurable_bounded_indicator {I : Set ℝ} (hI : MeasurableSet I) : measurable_bounded_on_fundamental_interval p (I.indicator 1) :=
  ⟨measurable_one.indicator hI, ⟨1, by
    rintro _ ⟨μ, -, rfl⟩
    by_cases hμ : μ ∈ I <;> simp [hμ]⟩⟩

private lemma indicator_norm_sq_eq_measure (D : CommonMeasureFamily W)
    {e : characteristic_locus → ZMod p} (he : siegel_uniformization_1 e) {I : Set ℝ} (hI : MeasurableSet I) :
    MetricCone.isi_100 (D.indicator_transform_at_six (I.indicator 1) e) ^ 2 = D.m.real I := by
  rw [← MetricCone.pairing_self_eq_norm_sq, CommonMeasureFamily.independent_sum_matrix_estimate D (measurable_bounded_indicator hI)
    (measurable_bounded_indicator hI) he]
  have hsq : ∀ μ, ((I.indicator 1 μ : NNReal) : ℝ) * (I.indicator 1 μ : NNReal) =
      I.indicator (1 : ℝ → ℝ) μ := by
    intro μ
    by_cases hμ : μ ∈ I <;> simp [hμ]
  simp_rw [hsq]
  exact integral_indicator_one hI

include hβ hE

omit [W.IsDense] in
theorem residue_weight_congr (hγ : measurable_bounded_on_fundamental_interval p γ) {E' : Option σ → characteristic_locus → ZMod p} (hle_121 : siegel_uniformization_1 fun ω o => E' o ω) :
    D.residue_weight β E a γ = D.residue_weight β E' a γ := by
  obtain ⟨g, hg⟩ := siegel_uniformization_1.exists_disjoint_reindexing hE hle_121
  have hb : g • D.indicator_transform_at_six γ (E none) = D.indicator_transform_at_six γ (E' none) := by
    rw [D.eqv γ hγ g _ (siegel_uniformization_1.tendsto_of_flat_valuation_transfer hE none), hg]
  have hr : g • D.polynomial_sum_bound β (fun α => E (some α)) = D.polynomial_sum_bound β fun α => E' (some α) := by
    rw [CommonMeasureFamily.polynomial_sum_bound_reindex D g hβ (uniformization_some hE)]
    simp only [hg]
  show Mri_100.filtration_pairing_integrand _ _ a = Mri_100.filtration_pairing_integrand _ _ a
  rw [← hb, ← hr, pairing_integrand_smul]

theorem residue_weight_smul (hγ : measurable_bounded_on_fundamental_interval p γ) (c : ℝ≥0) : D.residue_weight β E a (c • γ) = c ^ 2 * D.residue_weight β E a γ := by
  obtain ⟨ν, hν, Φ, f, -, g, hf, -, hg⟩ := exists_joint_indicator_representation D hβ hE hγ hγ
  show Mri_100.filtration_pairing_integrand _ _ a = _ * Mri_100.filtration_pairing_integrand _ _ a
  rw [CommonMeasureFamily.smul D hγ (siegel_uniformization_1.tendsto_of_flat_valuation_transfer hE none)]
  exact Mri_100.Flat.filtration_pairing_integrand_smul_left hf hg c a

theorem indicator_transform_distance_bound (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') :
    |√(D.residue_weight β E a γ) - √(D.residue_weight β E a γ')| ≤ dist (D.indicator_transform_at_six γ (E none)) (D.indicator_transform_at_six γ' (E none)) := by
  obtain ⟨ν, hν, Φ, f, f', g, hf, hf', hg⟩ := exists_joint_indicator_representation D hβ hE hγ hγ'
  exact Mri_100.Flat.sqrt_pairing_sub_le_dist hf hf' hg a

theorem residue_weight_add (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.residue_weight β E a (γ + γ') = D.residue_weight β E a γ + D.residue_weight β E a γ' := by
  obtain ⟨ν, hν, Φ, f, f', g, hf, hf', hg⟩ := exists_joint_indicator_representation D hβ hE hγ hγ'
  have he := siegel_uniformization_1.tendsto_of_flat_valuation_transfer hE none
  have hz := CommonMeasureFamily.bounded_polynomial_sum D hβ (uniformization_some hE)
  have hip : MetricCone.matrix_family_bilinear_form (D.indicator_transform_at_six γ (E none)) (D.indicator_transform_at_six γ' (E none)) = 0 := by
    rw [CommonMeasureFamily.independent_sum_matrix_estimate D hγ hγ' he]
    simp [← NNReal.coe_mul, h]
  have h_loc_20412 : MetricCone.matrix_family_bilinear_form (D.indicator_transform_at_six γ (E none)) (D.polynomial_sum_bound β fun α => E (some α)) = 0 :=
    CommonMeasureFamily.indicator_pairing_eq_zero D hγ hE (i := some) (fun t => Option.some_ne_none t) hz
  show Mri_100.filtration_pairing_integrand _ _ a = Mri_100.filtration_pairing_integrand _ _ a + Mri_100.filtration_pairing_integrand _ _ a
  rw [CommonMeasureFamily.add D hγ hγ' he]
  exact CommonMeasureFamily.pairing_zero_comparison D hγ he hE.1
    (CommonMeasureFamily.bounded_indicator_transform_of_uniformization D hγ' hE none) (observable_relation_transfer D hβ hE) hip h_loc_20412 hf hf' hg a

theorem residue_weight_one : D.residue_weight β E a 1 = val ((D.polynomial_sum_bound β fun α => E (some α)).step a) * Real.log p := by
  have he := siegel_uniformization_1.tendsto_of_flat_valuation_transfer hE none
  have hind := siegel_uniformization_1.indep_of_distinct_indices hE (a := none) (i := some)
    fun t => Option.some_ne_none t
  have hz := CommonMeasureFamily.bounded_polynomial_sum D hβ (uniformization_some hE)
  show Mri_100.filtration_pairing_integrand _ _ a = _
  rw [D.one _ he, Mri_100.pairing_integrand_eq (val_inf_eq_mul_of_dense hind hz) a,
    local_value_sq_eq he.1, siegel_uniformization_1.H he, ZMod.card]

private abbrev option_weight (σ : Type) : Option σ → ℕ
  | none => 2
  | some _ => 1

theorem residue_weight_comp_scale (hγ : measurable_bounded_on_fundamental_interval p γ) : D.residue_weight β E a (γ ∘ eventually_exists_algebraic_model p √2) = D.residue_weight β E a γ := by
  let q : Option σ → ℕ := fun o => o.elim 2 fun _ => 1
  have hq : ∀ o, 0 < q o := by rintro (_ | _) <;> simp [q]
  obtain ⟨E', hle_121⟩ := exists_uniform_residue_family p ((o : Option σ) × Fin (q o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, hx⟩ := CommonMeasureFamily.exists_joint_modular_model D q hq hE hle_121
  have h2 : (√2 : ℝ) = √((2 : ℕ) : ℝ) := by norm_num
  rw [h2]
  set h_loc_15055 := γ ∘ eventually_exists_algebraic_model p √((2 : ℕ) : ℝ)
  have h_loc_16019 : measurable_bounded_on_fundamental_interval p h_loc_15055 := measurable_bounded_on_fundamental_interval.eventually_exists_algebraic_model hγ (Real.sqrt_pos.2 (by norm_num))
  let i : Fin 2 → Option σ → (o : Option σ) × Fin (q o) := fun l o =>
    o.elim ⟨none, l⟩ fun α => ⟨some α, ⟨0, Nat.one_pos⟩⟩
  have hi : ∀ l, Function.Injective (i l) := by
    intro l
    rintro (_ | α) (_ | α') hh
    · rfl
    · exact absurd (congrArg Sigma.fst hh) nofun
    · exact absurd (congrArg Sigma.fst hh) nofun
    · exact congrArg some (Option.some.inj (congrArg Sigma.fst hh))
  let b : Fin 2 → W.M.F := fun l => D.indicator_transform_at_six h_loc_15055 (E' (i l none))
  let y : W.M.F := D.polynomial_sum_bound β fun α => E' (i 0 (some α))
  have h_loc_24041 : ∀ l, siegel_uniformization_1 fun ω o => E' (i l o) ω := fun l => siegel_uniformization_1.exists_integral_reindexing hle_121 (hi l)
  have hbx : D.indicator_transform_at_six γ (E none) = Fin_101.map_mem_cone_of_maps_generators φ hφ (x (none, ⟨γ, hγ⟩)) := (hx none ⟨γ, hγ⟩).1.symm
  have hrx : (D.polynomial_sum_bound β fun α => E (some α)) =
      Fin_101.map_mem_cone_of_maps_generators φ hφ (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) := by
    rw [map_finset_sum_character_1]
    exact congrArg _ <| funext fun α => (hx (some α) ⟨β α, hβ α⟩).1.symm
  have h_loc_2016 : Fin_101.map_mem_cone_of_maps_generators ψ hψ (x (none, ⟨γ, hγ⟩)) =
      (NNReal.sqrt ((2 : ℕ) : NNReal))⁻¹ • prime_power_fiber_scaling_finset_sum (Finset.univ : Finset (Fin 2)) b :=
    (hx none ⟨γ, hγ⟩).2
  have h_loc_14784 : Fin_101.map_mem_cone_of_maps_generators ψ hψ (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = y := by
    rw [map_finset_sum_character_1]
    refine congrArg (prime_power_fiber_scaling_finset_sum Finset.univ) (funext fun α => ?_)
    have hs : NNReal.sqrt ((q (some α) : ℕ) : NNReal) = 1 := by simp [q]
    have bounded_field_representation_one : (Finset.univ : Finset (Fin (q (some α)))) = {⟨0, Nat.one_pos⟩} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun l _ => Fin.ext (by
        have := l.2
        simp only [q, Option.elim_some] at this
        simp only
        omega)⟩
    rw [(hx (some α) ⟨β α, hβ α⟩).2, hs, inv_one, one_smul, bounded_field_representation_one]
    simp only [prime_power_fiber_scaling_finset_sum, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    rw [binary_sum_comm, zero_box_add_1]
    exact CommonMeasureFamily.indicator_transform_invariant D (hβ α) (siegel_uniformization_1.tendsto_of_flat_valuation_transfer hle_121 _) (q := q (some α)) (n := 0)
      (by simp [q])
  obtain ⟨ν, hν, Φ, hΦ⟩ := CommonMeasureFamily.exists_finite_measure_representation D hle_121 (J := Fin 2 ⊕ σ)
    (Sum.elim (fun l => i l none) fun α => i 0 (some α)) (Sum.elim (fun _ => h_loc_15055) β)
    (by rintro (_ | α); exacts [h_loc_16019, hβ α])
  have hb : ∀ l, Φ.Rep (fun ω => ω (Sum.inl l)) (b l) := fun l => hΦ (Sum.inl l)
  have hy : Φ.Rep (fun ω => ∑ α, ω (Sum.inr α)) y := rep_finset_sum Finset.univ fun α => hΦ (Sum.inr α)
  have hB : prime_power_fiber_scaling_finset_sum Finset.univ b = MetricCone.box (b 0) (b 1) := by
    have := rep_finset_sum Finset.univ hb
    simp only [Fin.sum_univ_two] at this
    exact Mri_100.Flat.plane_interpolation_bound this (Φ.add (hb 0) (hb 1))
  have h_loc_18600 : bou_100 (fun ω (_ : Unit) => E' (i 1 none) ω) (b 1) :=
    bou_100.mono (Eqv.exists_base_coordinates_of_galois_stable_line (D.eqv h_loc_15055 h_loc_16019) (siegel_uniformization_1.tendsto_of_flat_valuation_transfer hle_121 _))
      fun _ _ hω => congrFun hω ()
  have h_loc_24551 : bou_100 (fun ω α => E' (i 0 (some α)) ω) y :=
    CommonMeasureFamily.bounded_polynomial_sum D hβ (siegel_uniformization_1.exists_integral_reindexing hle_121 fun α α' hh => Option.some.inj (hi 0 hh))
  have hip : MetricCone.matrix_family_bilinear_form (b 0) (b 1) = 0 :=
    CommonMeasureFamily.indicator_pairing_eq_zero D h_loc_16019 hle_121 (i := fun _ : Unit => i 1 none)
      (fun _ hh => absurd (congrArg (fun s => s.2.val) hh) (by simp [i])) h_loc_18600
  have h_loc_20412 : MetricCone.matrix_family_bilinear_form (b 0) y = 0 :=
    CommonMeasureFamily.indicator_pairing_eq_zero D h_loc_16019 hle_121 (i := fun α => i 0 (some α))
      (fun _ hh => by have := congrArg Sigma.fst hh; simp [i] at this) h_loc_24551
  have hsplit : Mri_100.filtration_pairing_integrand (MetricCone.box (b 0) (b 1)) y a = Mri_100.filtration_pairing_integrand (b 0) y a + Mri_100.filtration_pairing_integrand (b 1) y a :=
    CommonMeasureFamily.pairing_zero_comparison D h_loc_16019 (siegel_uniformization_1.tendsto_of_flat_valuation_transfer hle_121 _) hle_121.1
      (CommonMeasureFamily.bounded_indicator_transform_of_uniformization D h_loc_16019 hle_121 _)
      (bou_100.mono h_loc_24551 fun _ _ hω => funext fun α => congrFun hω _)
      hip h_loc_20412 (hb 0) (hb 1) hy a
  have hconj : ∀ l, Mri_100.filtration_pairing_integrand (b l) y a = D.residue_weight β E a h_loc_15055 := by
    intro l
    rw [← residue_weight_congr D hβ (h_loc_24041 l) a h_loc_16019 hE]
    rfl
  show _ = Mri_100.filtration_pairing_integrand _ _ a
  rw [hbx, hrx, mapped_pairing_integrand, ← mapped_pairing_integrand ψ hψ, h_loc_2016, h_loc_14784, hB,
    Mri_100.Flat.filtration_pairing_integrand_smul_left (Φ.add (hb 0) (hb 1)) hy, hsplit, hconj, hconj]
  have hc : (((NNReal.sqrt ((2 : ℕ) : NNReal))⁻¹ : NNReal) : ℝ) ^ 2 = 1 / 2 := by
    push_cast
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hc]
  ring

theorem indicator_pairing_eq_val_mul_measure (hp : 3 ≤ p) {I : Set ℝ} (hI : MeasurableSet I) :
    D.residue_weight β E a (I.indicator 1) = val ((D.polynomial_sum_bound β fun α => E (some α)).step a) * D.m.real I := by
  have he := siegel_uniformization_1.tendsto_of_flat_valuation_transfer hE none
  have := CommonMeasureFamily.finite_model_measure D
  set s := val ((D.polynomial_sum_bound β fun α => E (some α)).step a)
  obtain ⟨ν, hν, h_loc_23427⟩ := exists_measure_of_dominated_additive_function D.m (fun J => D.residue_weight β E a (J.indicator 1))
    (fun _ _ => Mri_100.filtration_pairing_integrand_nonneg _ _ _)
    (fun _ blo_104 => (Mri_100.filtration_pairing_integrand_le _ _ _).trans (indicator_norm_sq_eq_measure D he blo_104).le)
    (fun J J' blo_104 hJ' hd => by
      rw [Set.indicator_union_of_disjoint hd]
      refine residue_weight_add D hβ hE a (measurable_bounded_indicator blo_104) (measurable_bounded_indicator hJ') fun μ => ?_
      by_cases hμ : μ ∈ J
      · simp [hμ, Set.disjoint_left.1 hd hμ]
      · simp [hμ])
  have huniv : ν.real Set.univ = s * Real.log p := by
    rw [h_loc_23427 _ MeasurableSet.univ, Set.indicator_univ]
    exact residue_weight_one D hβ hE a
  rw [← h_loc_23427 I hI, CommonMeasureFamily.measure_eq_real_line D hp]
  have exh_100 : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  rcases eq_or_ne s 0 with h0 | h0
  · rw [h0, zero_mul] at huniv ⊢
    exact le_antisymm (huniv ▸ measureReal_mono (Set.subset_univ I)) measureReal_nonneg
  have hs : 0 < s := by
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · nlinarith [measureReal_nonneg (μ := ν) (s := Set.univ)]
    · exact h1
  have hsupp : ν (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
    have blo_104 : MeasurableSet (Set.Ico 1 (p : ℝ))ᶜ := measurableSet_Ico.compl
    have hle := (h_loc_23427 _ blo_104).trans_le ((Mri_100.filtration_pairing_integrand_le _ _ _).trans (indicator_norm_sq_eq_measure D he blo_104).le)
    have hm0 : D.m.real (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
      simp [measureReal_def, CommonMeasureFamily.measure_compl_ico_eq_zero D]
    rw [hm0] at hle
    exact (measureReal_eq_zero_iff (measure_ne_top ν _)).1 (le_antisymm hle measureReal_nonneg)
  have h_loc_21134 : Measure.map (eventually_exists_algebraic_model p √2) ν = ν := by
    refine Measure.ext fun J blo_104 => ?_
    have hJ' : MeasurableSet (eventually_exists_algebraic_model p √2 ⁻¹' J) := measurable_parameter_map _ blo_104
    rw [Measure.map_apply (measurable_parameter_map (p := p) _) blo_104, ← ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top ν _) (measure_ne_top ν _)]
    change ν.real _ = ν.real _
    rw [h_loc_23427 _ hJ', h_loc_23427 _ blo_104]
    have hind : (eventually_exists_algebraic_model p √2 ⁻¹' J).indicator (1 : ℝ → NNReal) = J.indicator 1 ∘ eventually_exists_algebraic_model p √2 := by
      funext μ
      by_cases hμ : eventually_exists_algebraic_model p √2 μ ∈ J <;> simp [hμ]
    rw [hind]
    exact residue_weight_comp_scale D hβ hE a (measurable_bounded_indicator blo_104)
  set c : NNReal := (Real.toNNReal s)⁻¹
  have hc : (c : ℝ) = s⁻¹ := by simp [c, hs.le]
  have h_loc_17422 : ∀ J, (c • ν).real J = s⁻¹ * ν.real J := fun J => by
    simp [measureReal_def, hc]
  have h_le_2254 := invariant_interval_measure_unique hp (c • ν)
    (by simp [hsupp])
    (by rw [h_loc_17422, huniv]; field_simp)
    (by rw [Measure.map_smul, h_loc_21134]; exact (measurable_parameter_map (p := p) _).aemeasurable)
  rw [← h_le_2254, h_loc_17422]
  field_simp

private lemma indicator_transform_norm_sq_bound (hp : 3 ≤ p) (f : SimpleFunc ℝ NNReal) :
    D.residue_weight β E a f =
      val ((D.polynomial_sum_bound β fun α => E (some α)).step a) * MetricCone.isi_100 (D.indicator_transform_at_six f (E none)) ^ 2 := by
  have he := siegel_uniformization_1.tendsto_of_flat_valuation_transfer hE none
  refine SimpleFunc.induction (fun c {I} hI => ?_) (fun f g hdis hf hg => ?_) f
  · have hpc : ⇑(SimpleFunc.piecewise I hI (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) =
        c • I.indicator 1 := by
      funext μ
      by_cases hμ : μ ∈ I <;> simp [hμ]
    rw [hpc, residue_weight_smul D hβ hE a (measurable_bounded_indicator hI) c, indicator_pairing_eq_val_mul_measure D hβ hE a hp hI,
      CommonMeasureFamily.smul D (measurable_bounded_indicator hI) he, MetricCone.gauss_valuation_smul, mul_pow,
      indicator_norm_sq_eq_measure D he hI]
    ring
  · have hfg : ∀ μ, f μ * g μ = 0 := by
      intro μ
      by_cases hfμ : f μ = 0
      · simp [hfμ]
      · have h_le_2658 := Set.disjoint_left.1 hdis (Function.mem_support.2 hfμ)
        simp only [Function.mem_support, not_not] at h_le_2658
        simp [h_le_2658]
    have hip : MetricCone.matrix_family_bilinear_form (D.indicator_transform_at_six f (E none)) (D.indicator_transform_at_six g (E none)) = 0 := by
      rw [CommonMeasureFamily.independent_sum_matrix_estimate D (simple_func_measurable_bounded f) (simple_func_measurable_bounded g) he]
      simp [← NNReal.coe_mul, hfg]
    rw [SimpleFunc.coe_add, residue_weight_add D hβ hE a (simple_func_measurable_bounded f) (simple_func_measurable_bounded g) hfg,
      hf, hg, CommonMeasureFamily.add D (simple_func_measurable_bounded f) (simple_func_measurable_bounded g) he,
      MetricCone.norm_add_sq_1, hip]
    ring

theorem residue_weight_square_formula (hp : 3 ≤ p) (hγ : measurable_bounded_on_fundamental_interval p γ) :
    D.residue_weight β E a γ = val ((D.polynomial_sum_bound β fun α => E (some α)).step a) * isi_100 (D.indicator_transform_at_six γ (E none)) ^ 2 := by
  have he := siegel_uniformization_1.tendsto_of_flat_valuation_transfer hE none
  have := CommonMeasureFamily.finite_model_measure D
  set s := val ((D.polynomial_sum_bound β fun α => E (some α)).step a)
  have hs : 0 ≤ s := by
    have h1 := residue_weight_one D hβ hE a
    have h2 : 0 ≤ D.residue_weight β E a 1 := Mri_100.filtration_pairing_integrand_nonneg _ _ _
    have exh_100 : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    rw [h1] at h2
    exact nonneg_of_mul_nonneg_left h2 exh_100
  obtain ⟨f, hf⟩ := measurable_bounded_on_fundamental_interval.exists_simple_func_sq_error_tendsto_zero hγ
    (CommonMeasureFamily.measure_compl_ico_eq_zero D)
  set b := D.indicator_transform_at_six γ (E none)
  have hd : Filter.Tendsto (fun n => dist (D.indicator_transform_at_six (f n) (E none)) b) Filter.atTop (nhds 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hf
    rw [Real.sqrt_zero] at hsq
    refine hsq.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← CommonMeasureFamily.frame_dist_sq_eq_integral D (simple_func_measurable_bounded (f n)) hγ he,
      Real.sqrt_sq dist_nonneg]
  have hu : Filter.Tendsto (fun n => √(D.residue_weight β E a (f n))) Filter.atTop
      (nhds √(D.residue_weight β E a γ)) := by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) hd)
    rw [Real.norm_eq_abs]
    exact indicator_transform_distance_bound D hβ hE a (simple_func_measurable_bounded (f n)) hγ
  have wed_100 : Filter.Tendsto (fun n => √(D.residue_weight β E a (f n))) Filter.atTop
      (nhds (√s * MetricCone.isi_100 b)) := by
    have hmul := hd.const_mul √s
    rw [mul_zero] at hmul
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) hmul)
    rw [indicator_transform_norm_sq_bound D hβ hE a hp (f n), Real.sqrt_mul hs, Real.sqrt_sq (MetricCone.matrix_norm_nonneg _),
      Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ 0) (Real.sqrt_nonneg s)
  have hlim := tendsto_nhds_unique hu wed_100
  have h0 : 0 ≤ D.residue_weight β E a γ := Mri_100.filtration_pairing_integrand_nonneg _ _ _
  rw [← Real.sq_sqrt h0, hlim, mul_pow, Real.sq_sqrt hs]

end CommonMeasureFamily

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
