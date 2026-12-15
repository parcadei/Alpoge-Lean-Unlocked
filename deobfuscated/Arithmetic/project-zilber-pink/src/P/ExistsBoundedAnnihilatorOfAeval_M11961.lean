module

public import P.ExistsUniformTraceBound_M30734

public import P.ExistsChartForParameterFiber_M92508

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures.AdditivePairingCone
export _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures.AdditivePairingCone (cone_add_add_swap)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures.AdditivePairingCone
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
export _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures (EquivariantFiltrationPair pair_finset_sum finset_sum_character_congr_1 sum_character_eq_single finset_sum_character_zero observable_relation_comp_1)
export _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures (observable_relation_prime_power_zero_one coordinate_pair_relation uniform_comp_bijective)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (admissible_ray_prime_power residue_digits_bijective algebraic_independent_of_adjoin_eq_top)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures

open MetricCone Had_100

section Prod

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def sum_bilinear_columns_mul_transpose (x : (characteristic_locus → Γ) → W.M.F) (y : (characteristic_locus → Δ) → W.M.F) (e : characteristic_locus → Γ × Δ) : W.M.F :=
  x (Prod.fst ∘ e) ⊞₂ y (Prod.snd ∘ e)

theorem uniform_marginals_and_independence {e : characteristic_locus → Γ × Δ} (he : siegel_uniformization_1 e) :
    siegel_uniformization_1 (Prod.fst ∘ e) ∧ siegel_uniformization_1 (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) :=
  uniform_pair_iff.1 he

variable [W.IsDense]

theorem polar_cone_add {x : (characteristic_locus → Γ) → W.M.F} {y : (characteristic_locus → Δ) → W.M.F} (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y)
    {e : characteristic_locus → Γ} {e' : characteristic_locus → Δ} (he : siegel_uniformization_1 (exi_114 e e')) : mem_polar_cone_1 (x e ⊞₂ y e') :=
  let ⟨u, u', ind⟩ := uniform_pair_iff.1 he
  (indep_sum_polar_properties ind (hx.preserved_under_nonneg_shift e u) (hx.eqv.exists_base_coordinates_of_galois_stable_line u) (hy.eqv.exists_base_coordinates_of_galois_stable_line u')).2 (hy.preserved_under_nonneg_shift e' u')

omit [W.IsDense] in
theorem joint_parameter_comparison {x : (characteristic_locus → Γ) → W.M.F} {y : (characteristic_locus → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {e : characteristic_locus → Γ} {e' : characteristic_locus → Δ} (he : siegel_uniformization_1 (exi_114 e e')) :
    bou_100 (exi_114 e e') (x e ⊞₂ y e') := fun g hg => by
  rw [smul_box_add, hx.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 he).1 g (congrArg (Prod.fst ∘ ·) hg),
    hy.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 he).2.1 g (congrArg (Prod.snd ∘ ·) hg)]

theorem equivariant_assignment_sum_columns {x : (characteristic_locus → Γ) → W.M.F} {y : (characteristic_locus → Δ) → W.M.F} (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) :
    EquivariantFiltrationAssignment (sum_bilinear_columns_mul_transpose x y) :=
  ⟨fun g E hE => by
    rw [sum_bilinear_columns_mul_transpose, sum_bilinear_columns_mul_transpose, smul_box_add, hx.eqv g _ (uniform_marginals_and_independence hE).1, hy.eqv g _ (uniform_marginals_and_independence hE).2.1]; rfl,
    fun E hE => polar_cone_add hx hy hE⟩

omit [W.IsDense] in
theorem equivariant_filtration_smul_1 {x : (characteristic_locus → Γ) → W.M.F} (hx : EquivariantFiltrationAssignment x) (c : ℝ≥0) : EquivariantFiltrationAssignment fun e => c • x e :=
  ⟨fun g E hE => by rw [smul_comm, hx.eqv g E hE], fun E hE => (hx.preserved_under_nonneg_shift E hE).smul c⟩

variable [AddCommGroup Γ] [AddCommGroup Δ]

private theorem uniform_pair_add_right {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {E E' : characteristic_locus → Γ}
    (h : siegel_uniformization_1 (exi_114 E E')) : siegel_uniformization_1 (exi_114 (fun ω => E ω + E' ω) E') :=
  uniform_comp_bijective h (Equiv.bijective ⟨fun x : Γ × Γ => (x.1 + x.2, x.2), fun x => (x.1 - x.2, x.2),
    fun x => by simp, fun x => by simp⟩)

theorem bilinear_sum_mono {x x' : (characteristic_locus → Γ) → W.M.F} {y y' : (characteristic_locus → Δ) → W.M.F} (hx : EquivariantFiltrationAssignment x)
    (hx' : EquivariantFiltrationAssignment x') (hy : Eqv y) (hy' : Eqv y') (h : Le x x') (h' : Le y y') :
    Le (sum_bilinear_columns_mul_transpose x y) (sum_bilinear_columns_mul_transpose x' y') := by
  intro E E' hE
  have all : siegel_uniformization_1 (exi_114 (exi_114 (Prod.fst ∘ E) (Prod.fst ∘ E'))
      (exi_114 (Prod.snd ∘ E) (Prod.snd ∘ E'))) :=
    hE.comp (uniform_fibers_of_equiv (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨u, u', ind⟩ := uniform_pair_iff.1 all
  have prod := fun {a : characteristic_locus → Γ} {c : characteristic_locus → Δ} (ha : siegel_uniformization_1 (exi_114 a (Prod.fst ∘ E')))
      (hc : siegel_uniformization_1 (exi_114 c (Prod.snd ∘ E'))) (fa : observable_relation a (exi_114 (Prod.fst ∘ E) (Prod.fst ∘ E')))
      (trace_mul_nilpotent_eq_zero : observable_relation c (exi_114 (Prod.snd ∘ E) (Prod.snd ∘ E'))) =>
    (polar_cone_of_indep ind (hx.preserved_under_nonneg_shift _ (uniform_pair_iff.1 ha).1) (hx'.preserved_under_nonneg_shift _ (uniform_pair_iff.1 u).2.1)
      (polar_cone_add hx hx' ha) ((hx.eqv.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 ha).1).mono fa)
      ((hx'.eqv.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 u).2.1).mono (coordinate_pair_relation _ _))
      ((hy.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 hc).1).mono trace_mul_nilpotent_eq_zero)
      ((hy'.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 u').2.1).mono (coordinate_pair_relation _ _))).2.2
  have l := prod (uniform_pair_add_right u) (uniform_pair_add_right u')
    (observable_relation_comp_1 _ fun c : Γ × Γ => c.1 + c.2) (observable_relation_comp_1 _ fun c : Δ × Δ => c.1 + c.2)
  have r := prod u u' (observable_relation_prime_power_zero_one _ _) (observable_relation_prime_power_zero_one _ _)
  simp only [sum_bilinear_columns_mul_transpose] at l r ⊢
  exact l.trans ((congrArg₂ _ (h _ _ u) (h' _ _ u')).trans r.symm)

theorem EquivariantFiltrationPair.sum_bilinear_columns_mul_transpose {θ : ℝ≥0} {M P : (characteristic_locus → Γ) → W.M.F} {M' P' : (characteristic_locus → Δ) → W.M.F}
    (h : EquivariantFiltrationPair θ M P) (h' : EquivariantFiltrationPair θ M' P') : EquivariantFiltrationPair θ (sum_bilinear_columns_mul_transpose M M') (sum_bilinear_columns_mul_transpose P P') := by
  have finite_of_separating_valuations : ∀ e : characteristic_locus → Γ × Δ, siegel_uniformization_1 e →
      PrimeIndexedMeasures.sum_bilinear_columns_mul_transpose (fun e => θ • witt_lift_matrix_condition W e) (fun e => θ • witt_lift_matrix_condition W e) e = θ • witt_lift_matrix_condition W e :=
    fun e he => by
    rw [PrimeIndexedMeasures.sum_bilinear_columns_mul_transpose, ← smul_metric_cone_box, ← (independent_sum_and_orthogonality (uniform_marginals_and_independence he).2.2).1]; rfl
  refine ⟨equivariant_assignment_sum_columns h.valuation_prime_pow_mul_le h'.valuation_prime_pow_mul_le, equivariant_assignment_sum_columns h.prime_measure_cutoff h'.prime_measure_cutoff, fun e he => ?_, fun E E' hE => ?_,
    fun e he => ?_⟩
  · obtain ⟨u, u', ind⟩ := uniform_marginals_and_independence he
    rw [← finite_of_separating_valuations e he, PrimeIndexedMeasures.sum_bilinear_columns_mul_transpose, PrimeIndexedMeasures.sum_bilinear_columns_mul_transpose, PrimeIndexedMeasures.sum_bilinear_columns_mul_transpose, (polar_cone_of_indep ind (h.prime_measure_cutoff.preserved_under_nonneg_shift _ u)
      (h.valuation_prime_pow_mul_le.preserved_under_nonneg_shift _ u) (h.sum _ u ▸ (mem_polar_cone_of_local u.1).smul θ) (h.prime_measure_cutoff.eqv.exists_base_coordinates_of_galois_stable_line u) (h.valuation_prime_pow_mul_le.eqv.exists_base_coordinates_of_galois_stable_line u)
      (h'.prime_measure_cutoff.eqv.exists_base_coordinates_of_galois_stable_line u') (h'.valuation_prime_pow_mul_le.eqv.exists_base_coordinates_of_galois_stable_line u')).2.2, h.sum _ u, h'.sum _ u']
  · have u' := (uniform_pair_iff.1 hE).2.1
    show _ ⊞₂ θ • witt_lift_matrix_condition W E' = _ ⊞₂ θ • witt_lift_matrix_condition W E'
    rw [← finite_of_separating_valuations _ u', bilinear_sum_mono h.valuation_prime_pow_mul_le (equivariant_filtration_smul_1 equivariant_valuation_assignment θ) h'.valuation_prime_pow_mul_le.eqv (equivariant_filtration_smul_1 equivariant_valuation_assignment θ).eqv h.le h'.le
      E E' hE, finite_of_separating_valuations _ u']
  · simp only [PrimeIndexedMeasures.sum_bilinear_columns_mul_transpose]; rw [← h.neg _ (uniform_marginals_and_independence he).1, ← h'.neg _ (uniform_marginals_and_independence he).2.1]; rfl

end Prod

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n : ℕ}

def residue_coordinate_family_1 (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod (p ^ n) ≃ (Fin n → ZMod p) :=
  Equiv.ofBijective _ (residue_digits_bijective n)

def exi_101 (c c' : ZMod p) (L L' : characteristic_locus → ZMod (p ^ n)) : characteristic_locus → ZMod (p ^ n) := fun ω =>
  (residue_coordinate_family_1 p n).symm (c • residue_coordinate_family_1 p n (L ω) + c' • residue_coordinate_family_1 p n (L' ω))

theorem digit_equiv_symm_apply (v : Fin n → ZMod p) {i : ℕ} (hi : i < n) :
    admissible_ray_of_local_bounds p i ((residue_coordinate_family_1 p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((residue_coordinate_family_1 p n).apply_symm_apply v) ⟨i, hi⟩

theorem digit_comp_linear_combination (c c' : ZMod p) (L L' : characteristic_locus → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    admissible_ray_of_local_bounds p i ∘ exi_101 c c' L L' = fun ω => c * admissible_ray_of_local_bounds p i (L ω) + c' * admissible_ray_of_local_bounds p i (L' ω) := funext fun ω => by
  simp only [Function.comp_apply, exi_101, digit_equiv_symm_apply _ hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rfl

theorem uniformization_affine_change {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) {L L' : characteristic_locus → ZMod (p ^ n)}
    (h : siegel_uniformization_1 (exi_114 L L')) : siegel_uniformization_1 (exi_114 (exi_101 c c' L L') L') := by
  refine uniform_comp_bijective (f := fun x => ((residue_coordinate_family_1 p n).symm (c • residue_coordinate_family_1 p n x.1 + c' • residue_coordinate_family_1 p n x.2), x.2))
    h (Finite.injective_iff_bijective.1 ?_)
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  obtain ⟨e, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
  exact Prod.ext ((residue_coordinate_family_1 p n).injective (smul_right_injective _ hc
    (add_right_cancel ((residue_coordinate_family_1 p n).symm.injective e)))) rfl

theorem finite_group_coordinate_comparison {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {e : characteristic_locus → Γ} {e' : characteristic_locus → Δ}
    (h : siegel_uniformization_1 (exi_114 e e')) : siegel_uniformization_1 (exi_114 e' e) :=
  let ⟨u, u', ind⟩ := uniform_pair_iff.1 h
  uniform_pair_iff.2 ⟨u', u, ind.symm⟩

theorem uniformization_reduce {L L' : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 L L')) {i : ℕ} (hi : i < n) :
    siegel_uniformization_1 (exi_114 (admissible_ray_of_local_bounds p i ∘ L) (admissible_ray_of_local_bounds p i ∘ L')) :=
  let ⟨u, u', ind⟩ := uniform_pair_iff.1 h
  uniform_pair_iff.2 ⟨u.comp (admissible_ray_prime_power hi), u'.comp (admissible_ray_prime_power hi),
    ind.mono (observable_relation_comp_1 _ _) (observable_relation_comp_1 _ _)⟩

theorem siegel_uniformization_pair {Γ : Type} [Fintype Γ] {e e' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 e e')) :
    siegel_uniformization_1 fun ω (α : Fin 2) => ![e, e'] α ω := by
  have e₀ : (fun ω (α : Fin 2) => ![e, e'] α ω) = (piFinTwoEquiv fun _ => Γ).symm ∘ exi_114 e e' :=
    funext fun ω => funext fun α => by fin_cases α <;> rfl
  exact e₀ ▸ uniform_comp_bijective h (Equiv.bijective _)

variable [W.IsDense] (D : CommonMeasureFamily W) {γ γ' δ δ' : ℕ → ℝ → ℝ≥0}
  {L L' : characteristic_locus → ZMod (p ^ n)}

private theorem exists_common_indicator_set (D : CommonMeasureFamily W) {L L' : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 L L')) :
    ∃ K : Set W.M.F, AdditivePairingCone K ∧ (∀ γ, measurable_bounded_on_fundamental_interval p γ → ∀ i < n,
      D.indicator_transform_at_six γ (admissible_ray_of_local_bounds p i ∘ L) ∈ K ∧ D.indicator_transform_at_six γ (admissible_ray_of_local_bounds p i ∘ L') ∈ K) ∧ ∀ x ∈ K, mem_polar_cone_1 x := by
  obtain ⟨K, flat, mem, preserved_under_nonneg_shift, -⟩ := D.flat (E := fun (α : Fin n ⊕ Fin n) ω =>
    Sum.elim (fun i : Fin n => admissible_ray_of_local_bounds p i (L ω)) (fun i : Fin n => admissible_ray_of_local_bounds p i (L' ω)) α) (uniform_comp_bijective h
      (((residue_coordinate_family_1 p n).prodCongr (residue_coordinate_family_1 p n)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm).bijective)
  exact ⟨K, flat, fun γ hγ i hi => ⟨mem γ (.inl ⟨i, hi⟩) hγ, mem γ (.inr ⟨i, hi⟩) hγ⟩,
    fun x hx => (preserved_under_nonneg_shift x hx).1⟩

theorem indicator_transform_affine {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ')
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) {e e' : characteristic_locus → ZMod p} (he : siegel_uniformization_1 (exi_114 e e'))
    {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) :
    D.indicator_transform_at_six γ (fun ω => c * e ω + c' * e' ω) ⊞₂ D.indicator_transform_at_six γ' e' = D.indicator_transform_at_six γ e ⊞₂ D.indicator_transform_at_six γ' e' := by
  obtain ⟨u, u', -⟩ := uniform_pair_iff.1 he
  rcases eq_or_ne c' 0 with rfl | hc'
  · simpa only [zero_mul, add_zero] using congrArg (· ⊞₂ D.indicator_transform_at_six γ' e') (D.exists_adjoin_coeffs_of_valuation_cover hγ u hc)
  have := D.le hγ hγ' h _ _ (uniform_comp_bijective (f := fun x : ZMod p × ZMod p => (c * x.1, c' * x.2)) he
    (Finite.injective_iff_bijective.1 fun a b e => Prod.ext (mul_left_cancel₀ hc
      (congrArg Prod.fst e)) (mul_left_cancel₀ hc' (congrArg Prod.snd e))))
  rwa [D.exists_adjoin_coeffs_of_valuation_cover hγ' u' hc', D.exists_adjoin_coeffs_of_valuation_cover hγ u hc] at this

theorem paired_indicator_transform_estimate (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hγ' : ∀ i, measurable_bounded_on_fundamental_interval p (γ' i))
    (h : siegel_uniformization_1 (exi_114 L L')) : residue_profile_mem D n γ L ⊞₂ residue_profile_mem D n γ' L' = prime_power_fiber_scaling_finset_sum (Finset.range n)
      fun i => D.indicator_transform_at_six (γ i) (admissible_ray_of_local_bounds p i ∘ L) ⊞₂ D.indicator_transform_at_six (γ' i) (admissible_ray_of_local_bounds p i ∘ L') := by
  obtain ⟨K, flat, mem, -⟩ := exists_common_indicator_set D h
  exact pair_finset_sum flat (fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).1)
    fun i hi => (mem _ (hγ' i) i (Finset.mem_range.1 hi)).2

theorem residue_profile_add_2 (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hγ' : ∀ i, measurable_bounded_on_fundamental_interval p (γ' i))
    (hle : ∀ i, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ ≤ γ' i μ) (h : siegel_uniformization_1 (exi_114 L L')) {c : ZMod p}
    (hc : c ≠ 0) (c' : ZMod p) :
    residue_profile_mem D n γ (exi_101 c c' L L') ⊞₂ residue_profile_mem D n γ' L' = residue_profile_mem D n γ L ⊞₂ residue_profile_mem D n γ' L' := by
  rw [paired_indicator_transform_estimate D hγ hγ' (uniformization_affine_change hc c' h), paired_indicator_transform_estimate D hγ hγ' h]
  refine finset_sum_character_congr_1 fun i hi => ?_
  rw [digit_comp_linear_combination c c' L L' (Finset.mem_range.1 hi)]
  exact indicator_transform_affine D (hγ i) (hγ' i) (hle i) (uniformization_reduce h (Finset.mem_range.1 hi)) hc c'

theorem residue_profile_congr (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hγ' : ∀ i, measurable_bounded_on_fundamental_interval p (γ' i))
    (h : ∀ i < n, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ = γ' i μ) (hL : siegel_uniformization_1 L) :
    residue_profile_mem D n γ L = residue_profile_mem D n γ' L :=
  finset_sum_character_congr_1 fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (admissible_ray_prime_power (Finset.mem_range.1 hi)))
    (by filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae D.m from D.fundamental_measure_spec.2.1] with μ hμ
        exact h i (Finset.mem_range.1 hi) μ hμ)

theorem residue_profile_single {m : ℕ} (hm : m < n) (a : ℝ → ℝ≥0) (hL : siegel_uniformization_1 L) :
    residue_profile_mem D n (fun i => if i = m then a else 0) L = D.indicator_transform_at_six a (admissible_ray_of_local_bounds p m ∘ L) := by
  unfold residue_profile_mem
  rw [sum_character_eq_single (Finset.mem_range.2 hm) fun i hi eva_108 => ?_]
  · exact congrArg (D.indicator_transform_at_six · _) (by simp)
  · simpa only [eva_108, ↓reduceIte] using D.exists_bounded_local_ideal_expansion (hL.comp (admissible_ray_prime_power (Finset.mem_range.1 hi)))

theorem residue_profile_zero (hL : siegel_uniformization_1 L) : residue_profile_mem D n 0 L = 0 :=
  finset_sum_character_zero fun i hi => D.exists_bounded_local_ideal_expansion (hL.comp (admissible_ray_prime_power (Finset.mem_range.1 hi)))

theorem residue_profile_constant (θ : ℝ≥0) (hL : siegel_uniformization_1 L) : residue_profile_mem D n (fun _ _ => θ) L = θ • witt_lift_matrix_condition W L := by
  have e : (fun (_ : ℕ) (_ : ℝ) => θ) = θ • fun _ => (1 : ℝ → ℝ≥0) := by funext _ _; simp
  rw [e, (residue_profile_add_smul (D := D) (γ := fun _ => (1 : ℝ → ℝ≥0)) (γ' := fun _ => (1 : ℝ → ℝ≥0))
    (fun _ => .const 1) (fun _ => .const 1) θ hL).2.1, residue_profile_one hL]

theorem residue_profile_add_1 (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hγ' : ∀ i, measurable_bounded_on_fundamental_interval p (γ' i)) (hδ : ∀ i, measurable_bounded_on_fundamental_interval p (δ i))
    (prime_measure_eq_3 : ∀ i, measurable_bounded_on_fundamental_interval p (δ' i)) (h : siegel_uniformization_1 (exi_114 L L')) :
    residue_profile_mem D n (γ + δ) L ⊞₂ residue_profile_mem D n (γ' + δ') L' =
      (residue_profile_mem D n γ L ⊞₂ residue_profile_mem D n γ' L') ⊞₂ (residue_profile_mem D n δ L ⊞₂ residue_profile_mem D n δ' L') ∧
    matrix_family_bilinear_form (residue_profile_mem D n γ L ⊞₂ residue_profile_mem D n γ' L') (residue_profile_mem D n δ L ⊞₂ residue_profile_mem D n δ' L') =
      matrix_family_bilinear_form (residue_profile_mem D n γ L) (residue_profile_mem D n δ L) + matrix_family_bilinear_form (residue_profile_mem D n γ' L') (residue_profile_mem D n δ' L') := by
  obtain ⟨u, u', ind⟩ := uniform_pair_iff.1 h
  obtain ⟨K, flat, mem, -⟩ := exists_common_indicator_set D h
  have cone : BoxCone K := ⟨flat.zero, flat.smul, flat.box⟩
  have h_loc_13150 : ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, measurable_bounded_on_fundamental_interval p (γ i)) → residue_profile_mem D n γ L ∈ K ∧ residue_profile_mem D n γ L' ∈ K :=
    fun γ hγ => ⟨cone.prime_power_fiber_scaling_finset_sum fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).1,
      cone.prime_power_fiber_scaling_finset_sum fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).2⟩
  have ha := (h_loc_13150 γ hγ).1
  have hb := (h_loc_13150 δ hδ).1
  have hc := (h_loc_13150 γ' hγ').2
  have hd := (h_loc_13150 δ' prime_measure_eq_3).2
  rw [(residue_profile_add_smul hγ hδ 1 u).1, (residue_profile_add_smul hγ' prime_measure_eq_3 1 u').1]
  refine ⟨AdditivePairingCone.cone_add_add_swap flat ha hb hc hd, ?_⟩
  rw [flat.add _ hb _ hd _ (flat.box _ ha _ hc), matrix_family_pairing_comm _ (residue_profile_mem D n δ L),
    matrix_family_pairing_comm _ (residue_profile_mem D n δ' L'), flat.add _ ha _ hc _ hb, flat.add _ ha _ hc _ hd,
    bilinear_form_eq_zero_of_indep ind ((residue_profile_equivariant hδ).preserved_under_nonneg_shift _ u) ((residue_profile_equivariant hδ).eqv.exists_base_coordinates_of_galois_stable_line u) ((residue_profile_equivariant hγ').eqv.exists_base_coordinates_of_galois_stable_line u'),
    bilinear_form_eq_zero_of_indep ind.symm ((residue_profile_equivariant prime_measure_eq_3).preserved_under_nonneg_shift _ u') ((residue_profile_equivariant prime_measure_eq_3).eqv.exists_base_coordinates_of_galois_stable_line u')
      ((residue_profile_equivariant hγ).eqv.exists_base_coordinates_of_galois_stable_line u), matrix_family_pairing_comm (residue_profile_mem D n δ L), matrix_family_pairing_comm (residue_profile_mem D n δ' L')]
  ring

def weighted_characteristic_integral (D : CommonMeasureFamily W) (γ : ℕ → ℝ → ℝ≥0) (e : characteristic_locus → Fin n → ZMod p) : W.M.F :=
  residue_profile_mem D n γ ((residue_coordinate_family_1 p n).symm ∘ e)

theorem equivariant_weighted_integral (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) : EquivariantFiltrationAssignment (weighted_characteristic_integral (n := n) D γ) :=
  ⟨(residue_profile_equivariant (D := D) hγ).eqv.comp (uniform_fibers_of_equiv (residue_coordinate_family_1 p n).symm),
    fun E hE => (residue_profile_equivariant (D := D) hγ).preserved_under_nonneg_shift _ (hE.comp (uniform_fibers_of_equiv (residue_coordinate_family_1 p n).symm))⟩

theorem equivariant_pair_of_measurable (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (θ : ℝ≥0) :
    EquivariantFiltrationPair θ (weighted_characteristic_integral (n := n) D (γ ⊓ fun _ _ => θ)) (weighted_characteristic_integral D ((fun _ _ => θ) - γ)) := by
  have hM : ∀ i, measurable_bounded_on_fundamental_interval p ((γ ⊓ fun (_ : ℕ) (_ : ℝ) => θ) i) := fun i =>
    (hγ i).min measurable_const
  have hP : ∀ i, measurable_bounded_on_fundamental_interval p (((fun (_ : ℕ) (_ : ℝ) => θ) - γ) i) := fun i =>
    (measurable_bounded_on_fundamental_interval.const θ).fg_adjoin_and_is_transcendence_basis (hγ i).1
  have finite_of_separating_valuations : ∀ e : characteristic_locus → Fin n → ZMod p, witt_lift_matrix_condition W e = witt_lift_matrix_condition W ((residue_coordinate_family_1 p n).symm ∘ e) := fun e =>
    valuation_matrix_eq_of_same_fibers (fun a b h => (residue_coordinate_family_1 p n).symm.injective h) (observable_relation_comp_1 _ _)
  have valuation_eq_of_uniformization : ∀ {e : characteristic_locus → Fin n → ZMod p}, siegel_uniformization_1 e → siegel_uniformization_1 ((residue_coordinate_family_1 p n).symm ∘ e) := fun he =>
    uniform_comp_bijective he (residue_coordinate_family_1 p n).symm.bijective
  refine ⟨equivariant_weighted_integral D hM, equivariant_weighted_integral D hP, fun e he => ?_, fun E E' hE => ?_, fun e he => ?_⟩
  · rw [weighted_characteristic_integral, weighted_characteristic_integral, ← (residue_profile_add_smul hP hM 1 (valuation_eq_of_uniformization he)).1, finite_of_separating_valuations, show ((fun (_ : ℕ) (_ : ℝ) => θ) - γ) +
      (γ ⊓ fun (_ : ℕ) (_ : ℝ) => θ) = fun (_ : ℕ) (_ : ℝ) => θ from
      funext fun i => funext fun μ => by simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply,
        min_comm, tsub_add_min], residue_profile_constant D θ (valuation_eq_of_uniformization he)]
  · have hL : siegel_uniformization_1 (exi_114 ((residue_coordinate_family_1 p n).symm ∘ E) ((residue_coordinate_family_1 p n).symm ∘ E')) :=
      hE.comp (uniform_fibers_of_equiv ((residue_coordinate_family_1 p n).symm.prodCongr (residue_coordinate_family_1 p n).symm))
    simp only [weighted_characteristic_integral]
    rw [show (residue_coordinate_family_1 p n).symm ∘ (fun ω => E ω + E' ω) =
        exi_101 1 1 ((residue_coordinate_family_1 p n).symm ∘ E) ((residue_coordinate_family_1 p n).symm ∘ E') from funext fun ω => by simp [exi_101],
      finite_of_separating_valuations, ← residue_profile_constant D θ (uniform_pair_iff.1 hL).2.1]
    exact residue_profile_add_2 D hM (fun _ => measurable_bounded_on_fundamental_interval.const θ) (fun i μ _ => inf_le_right) hL one_ne_zero 1
  · refine finset_sum_character_congr_1 fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [show admissible_ray_of_local_bounds p i ∘ (residue_coordinate_family_1 p n).symm ∘ (fun ω => -e ω) =
      fun ω => (-1 : ZMod p) * (admissible_ray_of_local_bounds p i ∘ (residue_coordinate_family_1 p n).symm ∘ e) ω from funext fun ω => by
        simp [digit_equiv_symm_apply _ hi]]
    exact D.exists_adjoin_coeffs_of_valuation_cover (hM i) ((valuation_eq_of_uniformization he).comp (admissible_ray_prime_power hi)) (neg_ne_zero.2 one_ne_zero)

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
