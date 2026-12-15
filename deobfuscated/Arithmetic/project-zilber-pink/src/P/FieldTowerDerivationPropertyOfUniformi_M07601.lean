module
public import P.ComapTrivialOrDiscrete_M89046

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102.FiniteIntegration
open MetricCone configuration_space

variable {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {I : Finset N} {x x' : configuration_space N}

def field_tower_derivation_property_of_uniformity (I : Finset N) (Y Y' : RelationTerm N) : ℝ := √(exists_uniform_residue_bound I (Y ⊓ Y') - exists_uniform_residue_bound I Y') + √(exists_uniform_residue_bound I (Y ⊓ Y') - exists_uniform_residue_bound I Y)

theorem relation_distance_nonneg (I : Finset N) (Y Y' : RelationTerm N) : 0 ≤ field_tower_derivation_property_of_uniformity I Y Y' :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem relation_distance_self (I : Finset N) (Y : RelationTerm N) : field_tower_derivation_property_of_uniformity I Y Y = 0 := by simp [field_tower_derivation_property_of_uniformity]

theorem distance_eq_sqrt_mass_sub (m : NormalizedMeasureModel N) {Z Y : RelationTerm N} (int_109 : Z.power_series_evaluation_condition I) (le : Z ≤ Y) :
    dist (m.F (configuration_space.F Z)) (m.F (configuration_space.F Y)) = √(exists_uniform_residue_bound I Z - exists_uniform_residue_bound I Y) := by
  obtain ⟨hc, h_le_5853⟩ := exists_pairing_realization int_109 le
  have sq : dist (m.F (configuration_space.F Z)) (m.F (configuration_space.F Y)) ^ 2 = exists_uniform_residue_bound I Z - exists_uniform_residue_bound I Y := by
    rw [m.rep.dist_eq_configuration_dist configuration_chain_closed m.is_model_iff_integral_projective_family (chain_of_power_series_evaluation int_109) (chain_of_power_series_evaluation (int_109.trans le)) hc, dist_sq_eq_pairing_1 hc.1 hc.2.1,
      (exists_pairing_realization int_109 le_rfl).2, (exists_pairing_realization (int_109.trans le) le_rfl).2, h_le_5853]
    ring
  rw [← sq, Real.sqrt_sq dist_nonneg]

theorem dist_le_sqrt_inf_gaps (m : NormalizedMeasureModel N) {Y Y' : RelationTerm N} (hY : Y.power_series_evaluation_condition I) (hY' : Y'.power_series_evaluation_condition I) :
    dist (m.F (configuration_space.F Y)) (m.F (configuration_space.F Y')) ≤ field_tower_derivation_property_of_uniformity I Y Y' := by
  have hm : (Y ⊓ Y').power_series_evaluation_condition I := le_inf hY hY'
  refine (dist_triangle_left _ _ (m.F (configuration_space.F (Y ⊓ Y')))).trans_eq ?_
  rw [distance_eq_sqrt_mass_sub m hm inf_le_left, distance_eq_sqrt_mass_sub m hm inf_le_right, field_tower_derivation_property_of_uniformity, add_comm]

def configuration_finset_condition (x : configuration_space N) (B : Finset ℝ) : Prop :=
  ∀ s t, 0 < s → s ≤ t → (∀ b ∈ B, b < s ∨ t ≤ b) → x s = x t

omit [DecidableEq N] in
theorem configuration_finset_condition.mono {B B' : Finset ℝ} (h : configuration_finset_condition x B) (le : B ⊆ B') : configuration_finset_condition x B' :=
  fun s t hs hst hB => h s t hs hst fun b hb => hB b (le hb)

omit [DecidableEq N] in
theorem exists_positive_breakpoints (h : x.FiniteLeftContinuousFiltration I) : ∃ B : Finset ℝ, (∀ b ∈ B, 0 < b) ∧ configuration_finset_condition x B := by
  classical
  obtain ⟨mono, fin, left, -, -, -, -⟩ := h
  refine ⟨(fin.toFinset.image fun v => sSup {u | x u = v}).filter (0 < ·),
    fun b hb => (Finset.mem_filter.1 hb).2, fun s t hs hst hB => ?_⟩
  by_contra eva_108
  set S : Set ℝ := {u | x u = x s}
  have below : ∀ u ∈ S, u < t := fun u hu =>
    lt_of_not_ge fun hut => eva_108 (le_antisymm (mono hst) (hu ▸ mono hut))
  have ne : S.Nonempty := ⟨s, rfl⟩
  have ub : t ∈ upperBounds S := fun u hu => (below u hu).le
  have hs' : s ≤ sSup S := le_csSup ⟨t, ub⟩ rfl
  have lt : sSup S < t := by
    refine (csSup_le ne ub).lt_of_ne fun e => ?_
    obtain ⟨ε, hε, hc⟩ := left t
    obtain ⟨u, hu, hut⟩ := exists_lt_of_lt_csSup ne (show t - ε < sSup S by linarith)
    exact eva_108 (hu.symm.trans (hc u ⟨hut, ub hu⟩))
  rcases hB _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x s, fin.mem_toFinset.2 ⟨s, rfl⟩, rfl⟩,
    hs.trans_le hs'⟩) with h1 | h1 <;> linarith

omit [DecidableEq N] in
theorem configuration_finset_condition.com_108 {B : Finset ℝ} (h : configuration_finset_condition x B) {a : ℝ} (ha : 0 ≤ a) :
    configuration_finset_condition (com_108 a x) ((B.erase a).image (· - a)) := by
  intro s t hs hst hB
  show mat_100 (fun t => x (t + a)) s = mat_100 (fun t => x (t + a)) t
  rw [extension_eq_of_pos _ hs, extension_eq_of_pos _ (hs.trans_le hst)]
  refine h (s + a) (t + a) (by linarith) (by linarith) fun b hb => ?_
  rcases eq_or_ne b a with rfl | hba
  · left; linarith
  rcases hB (b - a) (Finset.mem_image.2 ⟨b, Finset.mem_erase.2 ⟨hba, hb⟩, rfl⟩) with h | h
  exacts [Or.inl (by linarith), Or.inr (by linarith)]

omit [DecidableEq N] in
theorem configuration_finset_condition.valuation_subring_eq_top_of_dim_zero (h : configuration_finset_condition x ∅) (on : x.FiniteLeftContinuousFiltration I) {t : ℝ} (ht : 0 < t) : x t = ⊤ := by
  obtain ⟨T, hT⟩ := on.high
  rw [h t (max t T) ht (le_max_left t T) (by simp)]
  exact top_unique (hT ▸ on.mono (le_max_right t T))

theorem integral_positive_ray_decomposition {f g : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → f t = c)
    (tail : ∀ t, 0 < t → g t = f (t + a)) (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn f (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, f t = a * c + ∫ t in Set.Ioi 0, g t := by
  have h1 : IntegrableOn f (Set.Ioc 0 a) :=
    (integrableOn_const (C := c) measure_Ioc_lt_top.ne).congr_fun
      (fun t ht => (first t ht.1 ht.2).symm) measurableSet_Ioc
  have shift : (Set.Ioi a).indicator f = fun t => (Set.Ioi 0).indicator g (t - a) := by
    funext t
    simp only [Set.indicator_apply, Set.mem_Ioi, sub_pos]
    split_ifs with ht
    · rw [tail _ (sub_pos.2 ht), sub_add_cancel]
    · rfl
  have h2 : IntegrableOn f (Set.Ioi a) := by
    rw [← integrable_indicator_iff measurableSet_Ioi, shift]
    exact ((integrable_indicator_iff measurableSet_Ioi).2 hg).comp_sub_right a
  have split : Set.Ioc 0 a ∪ Set.Ioi a = Set.Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi ha.le
  refine ⟨split ▸ h1.union h2, ?_⟩
  rw [← split, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2,
    setIntegral_congr_fun measurableSet_Ioc fun t ht => first t ht.1 ht.2, setIntegral_const,
    ← integral_indicator measurableSet_Ioi, shift, integral_sub_right_eq_self (fun t => (Set.Ioi 0).indicator g t) a,
    integral_indicator measurableSet_Ioi, split]
  simp [measureReal_def, ha.le]

theorem integrable_pair_criterion (m : NormalizedMeasureModel N) (n : ℕ) : ∀ {x x' : configuration_space N} (B : Finset ℝ), B.card ≤ n →
    (∀ b ∈ B, 0 < b) → x.ProjectiveKobayashiChain → x'.ProjectiveKobayashiChain → x.FiniteLeftContinuousFiltration I → x'.FiniteLeftContinuousFiltration I → configuration_finset_condition x B → configuration_finset_condition x' B →
      IntegrableOn (fun t => field_tower_derivation_property_of_uniformity I (x t) (x' t)) (Set.Ioi 0) ∧
      dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, field_tower_derivation_property_of_uniformity I (x t) (x' t) := by
  induction n with
  | zero =>
    intro x x' B hB _ hx hx' h h' b b'
    obtain rfl : B = ∅ := by simpa using hB
    obtain rfl : x = x' := funext fun t => (le_or_gt t 0).elim (fun ht => by rw [hx.2 t ht, hx'.2 t ht])
      fun ht => by rw [b.valuation_subring_eq_top_of_dim_zero h ht, b'.valuation_subring_eq_top_of_dim_zero h' ht]
    simp [relation_distance_self]
  | succ n ih =>
    intro x x' B hB pos hx hx' h h' b b'
    rcases B.eq_empty_or_nonempty with rfl | eva_108
    · exact ih ∅ (by simp) pos hx hx' h h' b b'
    set a := B.min' eva_108
    have ha : 0 < a := pos a (B.min'_mem eva_108)
    have first : ∀ {y : configuration_space N}, configuration_finset_condition y B → ∀ t : ℝ, 0 < t → t ≤ a → y t = y a :=
      fun hy t ht global_bound_of_local_estimates => hy t a ht global_bound_of_local_estimates fun c hc => Or.inr (B.min'_le c hc)
    have card : ((B.erase a).image (· - a)).card ≤ n :=
      Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem (B.min'_mem eva_108)]; omega)
    have pos' : ∀ c ∈ (B.erase a).image (· - a), 0 < c := by
      simp only [Finset.forall_mem_image, Finset.mem_erase, sub_pos]
      exact fun c ⟨hca, hc⟩ => (B.min'_le c hc).lt_of_ne' hca
    obtain ⟨rc, exists_residue_hom⟩ := comap_chain_and_filtration h ha.le
    obtain ⟨valuation_exponent_laws, rh'⟩ := comap_chain_and_filtration h' ha.le
    obtain ⟨int, le⟩ := ih _ card pos' rc valuation_exponent_laws exists_residue_hom rh' (b.com_108 ha.le) (b'.com_108 ha.le)
    obtain ⟨fint, canonical_height_condition_of_parabolic⟩ := integral_positive_ray_decomposition (f := fun t => field_tower_derivation_property_of_uniformity I (x t) (x' t)) (c := field_tower_derivation_property_of_uniformity I (x a) (x' a)) ha
      (fun t ht global_bound_of_local_estimates => by simp only [first b t ht global_bound_of_local_estimates, first b' t ht global_bound_of_local_estimates])
      (fun t ht => by simp only [FiniteIntegration.com_108, extension_eq_of_pos _ ht]) int
    refine ⟨fint, ?_⟩
    rw [filtration_split_at_constant m hx h (a := (⟨a, ha.le⟩ : ℝ≥0)) ha (first b),
      filtration_split_at_constant m hx' h' (a := (⟨a, ha.le⟩ : ℝ≥0)) ha (first b'), canonical_height_condition_of_parabolic]
    refine (dist_translate_scaled_sum _ _ _ _).trans (add_le_add ?_ le)
    erw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left (dist_le_sqrt_inf_gaps m (h.pos a ha) (h'.pos a ha)) ha.le

theorem dist_le_of_approx_minimizers (m : NormalizedMeasureModel N) (hx : x.ProjectiveKobayashiChain) (hx' : x'.ProjectiveKobayashiChain) (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) :
    dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, field_tower_derivation_property_of_uniformity I (x t) (x' t) := by
  obtain ⟨B, hB, uniform_arithmetic_bounds⟩ := exists_positive_breakpoints h
  obtain ⟨B', hB', h_arg_8936⟩ := exists_positive_breakpoints h'
  exact (integrable_pair_criterion m _ (B ∪ B') le_rfl
    (fun b hb => (Finset.mem_union.1 hb).elim (hB b) (hB' b)) hx hx' h h'
    (uniform_arithmetic_bounds.mono Finset.subset_union_left) (h_arg_8936.mono Finset.subset_union_right)).2

theorem dist_map_le_of_uniform_bound (m : NormalizedMeasureModel N) (hx : x.ProjectiveKobayashiChain) (hx' : x'.ProjectiveKobayashiChain) (h : x.FiniteLeftContinuousFiltration I) (h' : x'.FiniteLeftContinuousFiltration I) {T ε : ℝ}
    (hT : 0 ≤ T) (top : ∀ t, T < t → x t = x' t) (close : ∀ t, 0 < t → field_tower_derivation_property_of_uniformity I (x t) (x' t) ≤ ε) :
    dist (m.F x) (m.F x') ≤ T * ε := by
  refine (dist_le_of_approx_minimizers m hx hx' h h').trans ?_
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc 0 T) measurableSet_Ioi
    Set.Ioc_subset_Ioi_self fun t ht => ?_]
  · refine (Real.le_norm_self _).trans <|
      (norm_setIntegral_le_of_norm_le_const (C := ε) measure_Ioc_lt_top fun t ht => ?_).trans_eq
        (by simp [measureReal_def, hT, mul_comm])
    rw [Real.norm_of_nonneg (relation_distance_nonneg I _ _)]
    exact close t ht.1
  · rw [top t (lt_of_not_ge fun hle => ht.2 ⟨ht.1, hle⟩), relation_distance_self]

end Ari_102.FiniteIntegration
