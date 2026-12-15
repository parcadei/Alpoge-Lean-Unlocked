module

public import P.FiniteScaleParameters_M19417

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasure_3
open MetricCone

section Defs
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {q P : ℕ} [NeZero q] [NeZero P] (l ρ : ℝ≥0)
  (yo : (characteristic_locus → ZMod q) → W.M.F)

def eva_110 (X : characteristic_locus → ZMod q) (E : characteristic_locus → ZMod P) : W.M.F := ρ • yo (valuation_of_directional_difference X fun ω => -exists_uniform_adjoint_residual_bound E ω) ⊞₂ l • witt_lift_matrix_condition W X
open Classical in
def padic_family_element (E : characteristic_locus → ZMod P) : W.M.F :=
  if h : ∃ X : characteristic_locus → ZMod q, siegel_uniformization_1 (exi_114 X E) then filtration_level_condition_bounded_filtration_map E (eva_110 l ρ yo h.choose E) else 0

private theorem shifted_uniform_independent {Δ : Type} {X : characteristic_locus → ZMod q} {A : characteristic_locus → Δ} (hX : siegel_uniformization_1 X) (hi : Indep X A)
    (f : Δ → ℤ) : siegel_uniformization_1 (valuation_of_directional_difference X fun ω => f (A ω)) ∧ Indep (valuation_of_directional_difference X fun ω => f (A ω)) A :=
  hi.finite_polynomial_system_estimate hX fun c => Equiv.addRight (f c : ZMod q)

private theorem observable_relation_neg_residual {m : ℕ} (E : characteristic_locus → ZMod m) : observable_relation (fun ω => -exists_uniform_adjoint_residual_bound E ω) E :=
  fun ω ω' e => by simp only [exists_uniform_adjoint_residual_bound]; rw [e]

omit [NeZero q] in
private theorem directional_difference_relation {Δ : Type} {X : characteristic_locus → ZMod q} {Z : characteristic_locus → Δ} {V : characteristic_locus → ℤ} (hV : observable_relation V Z) :
    observable_relation (valuation_of_directional_difference X V) (exi_114 X Z) := fun ω ω' e => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  simp only [valuation_of_directional_difference, h₁, hV ω ω' h₂]

private theorem trace_relation_add_coordinate {Δ Θ : Type} [AddCommGroup Θ] (Z : characteristic_locus → Δ) (G : characteristic_locus → Θ) (c : Δ → Θ) :
    observable_relation (exi_114 Z fun ω => G ω + c (Z ω)) (exi_114 Z G) ∧
      observable_relation (exi_114 Z G) (exi_114 Z fun ω => G ω + c (Z ω)) := by
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => ?_⟩ <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  · simp only [exi_114, h₁, h₂]
  · simp only [h₁, add_left_inj] at h₂
    simp only [exi_114, h₁, h₂]

private theorem adjoin_embedding_of_generators {X : characteristic_locus → ZMod q} {E E' S : characteristic_locus → ZMod P} (hX : siegel_uniformization_1 X)
    (hi : Indep X (exi_114 E E'))
    (hS : siegel_uniformization_1 S ∧ Indep S E') (hf : observable_relation S (exi_114 E E')) : siegel_uniformization_1 (exi_114 X S) ∧ Indep E' (exi_114 X S) :=
  ⟨uniform_pair_iff.2 ⟨hX, hS.1, hi.mono (random_variable_relation_refl X) hf⟩,
    (Indep.indep_pair_reassoc (hi.mono (random_variable_relation_refl X) (observable_relation_pair_1 (coordinate_pair_relation E E') hf)) hS.2.symm).2⟩

variable {yo} (hy : Eqv yo) {X : characteristic_locus → ZMod q} {E : characteristic_locus → ZMod P}
theorem uniformization_coordinate_bound (hu : siegel_uniformization_1 (exi_114 X E)) : siegel_uniformization_1 (valuation_of_directional_difference X fun ω => -exists_uniform_adjoint_residual_bound E ω) :=
  (shifted_uniform_independent (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hu) (uniform_pair_iff.1 hu).2.2 fun c => -(c.val : ℤ)).1

include hy
private theorem bounded_prime_coordinate_projection (hu : siegel_uniformization_1 (exi_114 X E)) :
    bou_100 (exi_114 X E) (ρ • yo (valuation_of_directional_difference X fun ω => -exists_uniform_adjoint_residual_bound E ω)) ∧ bou_100 (exi_114 X E) (l • witt_lift_matrix_condition W X) :=
  ⟨bounded_smul_of_uniform hy (uniformization_coordinate_bound hu) (directional_difference_relation (observable_relation_neg_residual E)) ρ,
    bounded_and_zero_smul ((bounded_parameter_set_of_loc (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hu).1).mono (observable_relation_prime_power_zero_one X E)) l⟩

theorem eval_det_mul_det_reindex (hu : siegel_uniformization_1 (exi_114 X E)) (g : residue_coordinate_space) :
    g • eva_110 l ρ yo X E = eva_110 l ρ yo (prime_power_lift_condition_reindex g X) (prime_power_lift_condition_reindex g E) := by
  rw [eva_110, eva_110, smul_box_add, smul_comm g ρ, hy g _ (uniformization_coordinate_bound hu), smul_comm g l,
    smul_local_observable g (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hu).1]
  rfl

theorem determinant_evaluation_bounded (hu : siegel_uniformization_1 (exi_114 X E)) : bou_100 (exi_114 X E) (eva_110 l ρ yo X E) :=
  exists_uniform_witt_bound_1 (bounded_prime_coordinate_projection l ρ hy hu).1 (bounded_prime_coordinate_projection l ρ hy hu).2

theorem padic_element_eq_filtered_image (hu : siegel_uniformization_1 (exi_114 X E)) : padic_family_element l ρ yo E = filtration_level_condition_bounded_filtration_map E (eva_110 l ρ yo X E) := by
  have ex : ∃ X' : characteristic_locus → ZMod q, siegel_uniformization_1 (exi_114 X' E) := ⟨X, hu⟩
  rw [padic_family_element, dite_eq_left ex]
  obtain ⟨g, hg⟩ := conj' hu.1 ex.choose_spec.1 fun c => (hu.2 c).trans (ex.choose_spec.2 c).symm
  have hE : prime_power_lift_condition_reindex g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  calc filtration_level_condition_bounded_filtration_map E (eva_110 l ρ yo ex.choose E) = filtration_level_condition_bounded_filtration_map E (g • eva_110 l ρ yo X E) := by
        rw [eval_det_mul_det_reindex l ρ hy hu g, hE,
          show prime_power_lift_condition_reindex g X = ex.choose from funext fun ω => congrArg Prod.fst (congrFun hg ω)]
    _ = g • filtration_level_condition_bounded_filtration_map E (eva_110 l ρ yo X E) := by rw [smul_bounded_filtration_map, hE]
    _ = filtration_level_condition_bounded_filtration_map E (eva_110 l ρ yo X E) := bounded_filtration_map_mem E _ g hE

theorem padic_family_equiv : Eqv (padic_family_element l ρ yo : (characteristic_locus → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := exists_independent_subset_rank_bound (ZMod q) hE.1
  have hu : siegel_uniformization_1 (exi_114 X E) := uniform_pair_iff.2 ⟨hX, hE, hi⟩
  rw [padic_element_eq_filtered_image l ρ hy hu, smul_bounded_filtration_map, eval_det_mul_det_reindex l ρ hy hu g]
  exact (padic_element_eq_filtered_image l ρ hy (X := prime_power_lift_condition_reindex g X) (E := prime_power_lift_condition_reindex g E) (hu.prime_power_lift_condition_reindex g)).symm

theorem bounded_filtration_map_block_sum [W.IsDense] {Γ : Type} {Z : characteristic_locus → Γ} (hu : siegel_uniformization_1 (exi_114 X E))
    (hi : Indep Z (exi_114 X E)) {a : W.M.F}
    (hN : mem_polar_cone_1 a) (ha : bou_100 Z a) : a ⊞₂ padic_family_element l ρ yo E = filtration_level_condition_bounded_filtration_map (exi_114 Z E) (a ⊞₂ eva_110 l ρ yo X E) := by
  rw [padic_element_eq_filtered_image l ρ hy hu, filtration_map_independent_sum hi (coordinate_pair_relation X E) hN ha (determinant_evaluation_bounded l ρ hy hu)]

end Defs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : Tow_100 W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (characteristic_locus → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : DirectionalOscillationBound T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)

omit [Fact p.Prime] in
private theorem adjoint_residual_lt_prime_pow (E : characteristic_locus → ZMod (p ^ n)) (ω : characteristic_locus) :
    (0 : ℝ) ≤ exists_uniform_adjoint_residual_bound E ω ∧ (exists_uniform_adjoint_residual_bound E ω : ℝ) < (p : ℝ) ^ n := by
  have := ZMod.val_lt (E ω)
  simp only [exists_uniform_adjoint_residual_bound, Int.cast_natCast]
  exact ⟨by positivity, by exact_mod_cast this⟩

omit [NeZero p] in
private theorem pow_le_span_bounded_monomials : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)

omit [Fact p.Prime] [NeZero p] in
private theorem gluing_trace_relation (E E' : characteristic_locus → ZMod (p ^ n)) (s : ℤ) : observable_relation (homogeneous_gluing_base_change E E' s) (exi_114 E E') :=
    fun ω ω' e => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  simp only [homogeneous_gluing_base_change, h₁, h₂]

omit [Fact p.Prime] in
private theorem indep_glued_trace (s : ℤ) {E E' : characteristic_locus → ZMod (p ^ n)} (hu : siegel_uniformization_1 (exi_114 E E')) {X : characteristic_locus → ZMod q}
    (hX : siegel_uniformization_1 X) (hi : Indep X (exi_114 E E')) :
    siegel_uniformization_1 (exi_114 X (homogeneous_gluing_base_change E E' s)) ∧ Indep E' (exi_114 X (homogeneous_gluing_base_change E E' s)) :=
  adjoin_embedding_of_generators (S := homogeneous_gluing_base_change E E' s) hX hi ((uniform_pair_iff.1 hu).2.2.finite_polynomial_system_estimate (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hu)
    fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c)) (gluing_trace_relation E E' s)

include hy in
private theorem gluing_independence_transfer (s : ℤ) {E E' : characteristic_locus → ZMod (p ^ n)} {X X' : characteristic_locus → ZMod q}
    (h₁ : siegel_uniformization_1 (exi_114 X (homogeneous_gluing_base_change E E' s)) ∧ Indep E' (exi_114 X (homogeneous_gluing_base_change E E' s)))
    (h₂ : siegel_uniformization_1 (exi_114 X' E) ∧ Indep E' (exi_114 X' E)) {a : W.M.F} (hN : mem_polar_cone_1 a) (ha : bou_100 E' a) :
    dist (a ⊞₂ padic_family_element l ρ yo (homogeneous_gluing_base_change E E' s)) (a ⊞₂ padic_family_element l ρ yo E) ≤
      dist (a ⊞₂ eva_110 l ρ yo X (homogeneous_gluing_base_change E E' s)) (a ⊞₂ eva_110 l ρ yo X' E) := by
  have h := trace_relation_add_coordinate E' E fun e => (s : ZMod (p ^ n)) * e
  rw [bounded_filtration_map_block_sum l ρ hy h₁.1 h₁.2 hN ha, bounded_filtration_map_block_sum l ρ hy h₂.1 h₂.2 hN ha,
    filtration_map_eq_of_mutual_observability (Z := exi_114 E' (homogeneous_gluing_base_change E E' s)) h.1 h.2]
  exact dist_filtration_map_le_1 _ _ _

include hj hP hm

omit [W.IsDense] in
theorem observable_residue_bound {Δ : Type} {X : characteristic_locus → ZMod q} {A : characteristic_locus → Δ} {V : characteristic_locus → ℤ} {E : characteristic_locus → ZMod (p ^ n)}
    (hX : siegel_uniformization_1 X) (hi : Indep X A) (hV : observable_relation V A) (hE : observable_relation E A)
    (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (valuation_of_directional_difference X fun ω => V ω - exists_uniform_adjoint_residual_bound E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (hi.mono (random_variable_relation_refl X) fun ω ω' e => ?_) fun ω => ⟨?_, ?_⟩
  · show V ω - exists_uniform_adjoint_residual_bound E ω = V ω' - exists_uniform_adjoint_residual_bound E ω'
    rw [hV ω ω' e, exists_uniform_adjoint_residual_bound, exists_uniform_adjoint_residual_bound, hE ω ω' e]
  · have h : ((p ^ n : ℕ) : ℤ) ∣ V ω - exists_uniform_adjoint_residual_bound E ω := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res ω, exists_uniform_adjoint_residual_bound, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
    exact (pow_dvd_pow (p : ℤ) hj).trans (by exact_mod_cast h)
  · have := adjoint_residual_lt_prime_pow E ω
    have := size ω
    have := pow_le_span_bounded_monomials (p := p) (n := n)
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith

omit [W.IsDense] in
private theorem gluing_residual_estimate {s : ℕ} (hs : s ≤ p) {E E' : characteristic_locus → ZMod (p ^ n)} {Y : characteristic_locus → ZMod q}
    (hY : siegel_uniformization_1 Y) (hi : Indep Y (exi_114 E E')) :
    dist (yo (valuation_of_directional_difference Y fun ω => (exists_uniform_adjoint_residual_bound E ω + s * exists_uniform_adjoint_residual_bound E' ω) - exists_uniform_adjoint_residual_bound (homogeneous_gluing_base_change E E' s) ω)) (yo Y) ≤ δ := by
  refine observable_residue_bound hj hP hm hY hi (fun ω ω' e => ?_) (gluing_trace_relation E E' s) (fun ω => by simp [exists_uniform_adjoint_residual_bound, homogeneous_gluing_base_change])
    fun ω => ?_
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    simp only [exists_uniform_adjoint_residual_bound, h₁, h₂]
  · have := adjoint_residual_lt_prime_pow E ω
    have h' := adjoint_residual_lt_prime_pow E' ω
    have : (s : ℝ) * exists_uniform_adjoint_residual_bound E' ω ≤ (p : ℝ) ^ (n + 1) := by
      rw [pow_succ']
      exact mul_le_mul (by exact_mod_cast hs) h'.2.le h'.1 (Nat.cast_nonneg p)
    have := pow_le_span_bounded_monomials (p := p) (n := n)
    have := (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
    push_cast
    constructor <;> nlinarith

include hy
theorem padic_family_equiv_smul : observable_family_close (ρ * δ) (padic_family_element l ρ yo : (characteristic_locus → ZMod (p ^ n)) → W.M.F) fun E => l • witt_lift_matrix_condition W E := by
  intro E E' hu
  obtain ⟨X, hX, h_loc_15161⟩ := exists_independent_subset_rank_bound (ZMod q) hu.1
  obtain ⟨-, hle_121, h_loc_108⟩ := uniform_pair_iff.1 hu
  have h₂ : siegel_uniformization_1 (valuation_of_directional_difference X fun ω => -exists_uniform_adjoint_residual_bound E' ω) ∧ Indep (valuation_of_directional_difference X fun ω => -exists_uniform_adjoint_residual_bound E' ω) (exi_114 E E') :=
    shifted_uniform_independent hX h_loc_15161 fun c => -(c.2.val : ℤ)
  have hY : siegel_uniformization_1 (valuation_of_directional_difference (valuation_of_directional_difference X fun ω => -exists_uniform_adjoint_residual_bound E' ω) fun ω => -exists_uniform_adjoint_residual_bound E ω) ∧
      Indep (valuation_of_directional_difference (valuation_of_directional_difference X fun ω => -exists_uniform_adjoint_residual_bound E' ω) fun ω => -exists_uniform_adjoint_residual_bound E ω) (exi_114 E E') :=
    shifted_uniform_independent h₂.1 h₂.2 fun c => -(c.1.val : ℤ)
  have p₁ := indep_glued_trace 1 hu hX h_loc_15161
  have p₂ := adjoin_embedding_of_generators h₂.1 h₂.2 ⟨FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hu, h_loc_108⟩ (observable_relation_prime_power_zero_one E E')
  have nonarchimedean_sum_le_one_mul : mem_polar_cone_1 (l • witt_lift_matrix_condition W E') := (mem_polar_cone_of_local hle_121.1).smul l
  have fa : bou_100 E' (l • witt_lift_matrix_condition W E') := bounded_and_zero_smul (bounded_parameter_set_of_loc hle_121.1) l
  have h := trace_relation_add_coordinate E' X fun e : ZMod (p ^ n) => ((-(e.val : ℤ) : ℤ) : ZMod q)
  rw [show (fun ω => E ω + E' ω) = homogeneous_gluing_base_change E E' 1 from funext fun ω => by simp [homogeneous_gluing_base_change],
    binary_sum_comm _ (l • witt_lift_matrix_condition W E'), binary_sum_comm _ (l • witt_lift_matrix_condition W E')]
  refine (gluing_independence_transfer hy l ρ 1 p₁ p₂ nonarchimedean_sum_le_one_mul fa).trans ?_
  have f₁ := bounded_prime_coordinate_projection l ρ hy p₁.1
  have f₂ := bounded_prime_coordinate_projection l ρ hy p₂.1
  rw [eva_110, eva_110, independent_parameter_bound p₁.2 nonarchimedean_sum_le_one_mul fa f₁.1 f₁.2, independent_parameter_bound p₂.2 nonarchimedean_sum_le_one_mul fa f₂.1 f₂.2, ← smul_metric_cone_box, ← smul_metric_cone_box,
    ← (independent_sum_and_orthogonality (p₁.2.mono (random_variable_relation_refl E') (observable_relation_prime_power_zero_one _ _))).1,
    ← (independent_sum_and_orthogonality (p₂.2.mono (random_variable_relation_refl E') (observable_relation_prime_power_zero_one _ _))).1, valuation_matrix_eq_of_same_fibers h.2 h.1]
  refine (uniform_pair_bounded_comparison _ _ _).trans ?_
  rw [MetricCone.dist_smul_smul]
  refine mul_le_mul_of_nonneg_left ?_ ρ.2
  convert gluing_residual_estimate hj hP hm (Fact.out : p.Prime).one_lt.le hY.1 hY.2 using 3
  funext ω
  simp only [valuation_of_directional_difference]
  push_cast
  ring

theorem padic_family_distance_le {E E' : characteristic_locus → ZMod (p ^ n)} (hu : siegel_uniformization_1 (exi_114 E E')) :
    dist (ρ • nonnegative_scale_3 η lam • T.G j E' ⊞₂ padic_family_element l ρ yo (homogeneous_gluing_base_change E E' p))
      (ρ • nonnegative_scale_3 η lam • T.G j E' ⊞₂ padic_family_element l ρ yo E) ≤ 2 * (ρ * δ) := by
  obtain ⟨X, hX, h_loc_15161⟩ := exists_independent_subset_rank_bound (ZMod q) hu.1
  obtain ⟨-, hle_121, h_loc_108⟩ := uniform_pair_iff.1 hu
  have h₁ := shifted_uniform_independent hX h_loc_15161 fun c => -(c.1.val : ℤ)
  have hY : siegel_uniformization_1 (valuation_of_directional_difference (valuation_of_directional_difference X fun ω => -exists_uniform_adjoint_residual_bound E ω) fun ω => -(p * exists_uniform_adjoint_residual_bound E' ω)) ∧
      Indep (valuation_of_directional_difference (valuation_of_directional_difference X fun ω => -exists_uniform_adjoint_residual_bound E ω) fun ω => -(p * exists_uniform_adjoint_residual_bound E' ω)) (exi_114 E E') :=
    shifted_uniform_independent h₁.1 h₁.2 fun c => -(p * (c.2.val : ℤ))
  have p₁ := indep_glued_trace p hu hX h_loc_15161
  have p₂ := adjoin_embedding_of_generators hX h_loc_15161 ⟨FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hu, h_loc_108⟩ (observable_relation_prime_power_zero_one E E')
  have equivariant_filtration_assignment_of_approx := T.equivariant_filtration_of_le j hj.le
  have nonarchimedean_sum_le_one_mul : mem_polar_cone_1 (ρ • nonnegative_scale_3 η lam • T.G j E') := ((equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift E' hle_121).smul _).smul ρ
  have fa : bou_100 E' (ρ • nonnegative_scale_3 η lam • T.G j E') := bounded_and_zero_smul (bounded_and_zero_smul (equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line hle_121) _) ρ
  refine (gluing_independence_transfer hy l ρ p p₁ p₂ nonarchimedean_sum_le_one_mul fa).trans ?_
  have f₁ := bounded_prime_coordinate_projection l ρ hy p₁.1
  have f₂ := bounded_prime_coordinate_projection l ρ hy p₂.1
  rw [eva_110, eva_110, (indep_dist_and_assoc p₁.2 nonarchimedean_sum_le_one_mul fa f₁.1 f₁.2).2, (indep_dist_and_assoc p₂.2 nonarchimedean_sum_le_one_mul fa f₂.1 f₂.2).2,
    ← smul_metric_cone_box, ← smul_metric_cone_box,
    binary_sum_comm (nonnegative_scale_3 η lam • T.G j E'), binary_sum_comm (nonnegative_scale_3 η lam • T.G j E')]
  refine (uniform_pair_bounded_comparison _ _ _).trans ?_
  rw [MetricCone.dist_smul_smul, show 2 * ((ρ : ℝ) * δ) = ρ * (δ + δ) by ring]
  refine mul_le_mul_of_nonneg_left ((dist_triangle _ (yo (valuation_of_directional_difference (valuation_of_directional_difference X fun ω => -exists_uniform_adjoint_residual_bound E ω)
    fun ω => -(p * exists_uniform_adjoint_residual_bound E' ω)) ⊞₂ nonnegative_scale_3 η lam • T.G j E') _).trans
    (add_le_add ((uniform_pair_bounded_comparison _ _ _).trans ?_)
      (hP.two _ E' (uniform_pair_iff.2 ⟨h₁.1, hle_121, h₁.2.mono (random_variable_relation_refl _) (coordinate_pair_relation E E')⟩)))) ρ.2
  convert gluing_residual_estimate hj hP hm le_rfl hY.1 hY.2 using 3
  funext ω
  simp only [valuation_of_directional_difference]
  push_cast
  ring

end Ari_102.PrimeLocalAnalysis.ModularMeasure_3
