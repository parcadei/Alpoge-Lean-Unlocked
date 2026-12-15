module

public import P.ExistsUniformTraceBound_M30734
public import P.ExistsChartForParameterFiber_M82390

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open MetricCone Had_100

section Prod
variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
def sum_bilinear_columns_mul_transpose (x : (characteristic_locus → Γ) → W.M.F) (y : (characteristic_locus → Δ) → W.M.F) (e : characteristic_locus → Γ × Δ) : W.M.F :=
  x (Prod.fst ∘ e) ⊞₂ y (Prod.snd ∘ e)

theorem uniform_marginals_and_independence {e : characteristic_locus → Γ × Δ} (he : siegel_uniformization_1 e) :
    siegel_uniformization_1 (Prod.fst ∘ e) ∧ siegel_uniformization_1 (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) := uniform_pair_iff.1 he

variable [W.IsDense]
theorem polar_cone_add {x : (characteristic_locus → Γ) → W.M.F} {y : (characteristic_locus → Δ) → W.M.F} (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) {e : characteristic_locus → Γ}
    {e' : characteristic_locus → Δ} (he : siegel_uniformization_1 (exi_114 e e')) : mem_polar_cone_1 (x e ⊞₂ y e') :=
  let ⟨u, u', i⟩ := uniform_pair_iff.1 he
  (indep_sum_polar_properties i (hx.preserved_under_nonneg_shift e u) (hx.eqv.exists_base_coordinates_of_galois_stable_line u) (hy.eqv.exists_base_coordinates_of_galois_stable_line u')).2 (hy.preserved_under_nonneg_shift e' u')
omit [W.IsDense] in
theorem joint_parameter_comparison {x : (characteristic_locus → Γ) → W.M.F} {y : (characteristic_locus → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {e : characteristic_locus → Γ}
    {e' : characteristic_locus → Δ} (he : siegel_uniformization_1 (exi_114 e e')) : bou_100 (exi_114 e e') (x e ⊞₂ y e') :=
  let ⟨u, u', _⟩ := uniform_pair_iff.1 he
  (box_cone_and_is_closed_of_bounded_parameters _).1.box _ ((hx.exists_base_coordinates_of_galois_stable_line u).mono (observable_relation_prime_power_zero_one e e')) _ ((hy.exists_base_coordinates_of_galois_stable_line u').mono (coordinate_pair_relation e e'))

theorem equivariant_assignment_sum_columns {x : (characteristic_locus → Γ) → W.M.F} {y : (characteristic_locus → Δ) → W.M.F} (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) : EquivariantFiltrationAssignment (sum_bilinear_columns_mul_transpose x y) where
  eqv g e he := by
    rw [sum_bilinear_columns_mul_transpose, smul_box_add, hx.eqv g _ (uniform_marginals_and_independence he).1, hy.eqv g _ (uniform_marginals_and_independence he).2.1]; rfl
  preserved_under_nonneg_shift e he := polar_cone_add hx hy he
omit [W.IsDense] in
theorem equivariant_filtration_smul_1 {x : (characteristic_locus → Γ) → W.M.F} (hx : EquivariantFiltrationAssignment x) (c : ℝ≥0) : EquivariantFiltrationAssignment fun e => c • x e where
  eqv g e he := by rw [smul_comm, hx.eqv g e he]
  preserved_under_nonneg_shift e he := (hx.preserved_under_nonneg_shift e he).smul c

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem bilinear_sum_mono {x x' : (characteristic_locus → Γ) → W.M.F} {y y' : (characteristic_locus → Δ) → W.M.F} (hx : EquivariantFiltrationAssignment x) (hx' : EquivariantFiltrationAssignment x') (hy : Eqv y)
    (hy' : Eqv y') (h : Le x x') (h' : Le y y') : Le (sum_bilinear_columns_mul_transpose x y) (sum_bilinear_columns_mul_transpose x' y') := by
  have cone_add_add_swap : ∀ e e', siegel_uniformization_1 (exi_114 e e') → sum_bilinear_columns_mul_transpose x y e ⊞₂ sum_bilinear_columns_mul_transpose x' y' e' =
      (x (Prod.fst ∘ e) ⊞₂ x' (Prod.fst ∘ e')) ⊞₂ (y (Prod.snd ∘ e) ⊞₂ y' (Prod.snd ∘ e')) ∧
      siegel_uniformization_1 (exi_114 (Prod.fst ∘ e) (Prod.fst ∘ e')) ∧ siegel_uniformization_1 (exi_114 (Prod.snd ∘ e) (Prod.snd ∘ e')) := fun e e' he => by
    obtain ⟨u, u', i⟩ := uniform_marginals_and_independence (he.comp (uniform_fibers_of_equiv (Equiv.prodProdProdComm Γ Δ Γ Δ)))
    change siegel_uniformization_1 (exi_114 (Prod.fst ∘ e) (Prod.fst ∘ e')) at u
    change siegel_uniformization_1 (exi_114 (Prod.snd ∘ e) (Prod.snd ∘ e')) at u'
    exact ⟨(polar_cone_of_indep i (hx.preserved_under_nonneg_shift _ (uniform_marginals_and_independence u).1) (hx'.preserved_under_nonneg_shift _ (uniform_marginals_and_independence u).2.1) (polar_cone_add hx hx' u)
      ((hx.eqv.exists_base_coordinates_of_galois_stable_line (uniform_marginals_and_independence u).1).mono (observable_relation_comp_1 _ _)) ((hx'.eqv.exists_base_coordinates_of_galois_stable_line (uniform_marginals_and_independence u).2.1).mono (observable_relation_comp_1 _ _))
      ((hy.exists_base_coordinates_of_galois_stable_line (uniform_marginals_and_independence u').1).mono (observable_relation_comp_1 _ _))
      ((hy'.exists_base_coordinates_of_galois_stable_line (uniform_marginals_and_independence u').2.1).mono (observable_relation_comp_1 _ _))).2.2, u, u'⟩
  intro e e' he
  obtain ⟨u, u', i⟩ := uniform_pair_iff.1 he
  have sh := Indep.finite_polynomial_system_estimate u i fun z => Equiv.addRight z
  obtain ⟨e₂, u₁, finite_index_system_data⟩ := cone_add_add_swap e e' he
  rw [e₂, (cone_add_add_swap (fun ω => e ω + e' ω) e' (uniform_pair_iff.2 ⟨sh.1, u', sh.2⟩)).1, ← h _ _ u₁, ← h' _ _ finite_index_system_data]
  rfl

theorem EquivariantFiltrationPair.sum_bilinear_columns_mul_transpose {θ : ℝ≥0} {M P : (characteristic_locus → Γ) → W.M.F} {M' P' : (characteristic_locus → Δ) → W.M.F} (h : EquivariantFiltrationPair θ M P)
    (h' : EquivariantFiltrationPair θ M' P') : EquivariantFiltrationPair θ (sum_bilinear_columns_mul_transpose M M') (sum_bilinear_columns_mul_transpose P P') := by
  have top : ∀ e : characteristic_locus → Γ × Δ, siegel_uniformization_1 e → PrimeIndexedMeasures.sum_bilinear_columns_mul_transpose (fun e => θ • witt_lift_matrix_condition W e) (fun e => θ • witt_lift_matrix_condition W e) e = θ • witt_lift_matrix_condition W e :=
    fun e he => by rw [PrimeIndexedMeasures.sum_bilinear_columns_mul_transpose, ← smul_metric_cone_box, ← (independent_sum_and_orthogonality (uniform_marginals_and_independence he).2.2).1]; rfl
  refine ⟨equivariant_assignment_sum_columns h.valuation_prime_pow_mul_le h'.valuation_prime_pow_mul_le, equivariant_assignment_sum_columns h.prime_measure_cutoff h'.prime_measure_cutoff, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · obtain ⟨u, u', i⟩ := uniform_marginals_and_independence he
    rw [← top e he, PrimeIndexedMeasures.sum_bilinear_columns_mul_transpose, PrimeIndexedMeasures.sum_bilinear_columns_mul_transpose, PrimeIndexedMeasures.sum_bilinear_columns_mul_transpose, ← h.sum _ u, ← h'.sum _ u']
    exact (polar_cone_of_indep i (h.prime_measure_cutoff.preserved_under_nonneg_shift _ u) (h.valuation_prime_pow_mul_le.preserved_under_nonneg_shift _ u) (h.sum _ u ▸ (mem_polar_cone_of_local u.1).smul θ) (h.prime_measure_cutoff.eqv.exists_base_coordinates_of_galois_stable_line u)
      (h.valuation_prime_pow_mul_le.eqv.exists_base_coordinates_of_galois_stable_line u) (h'.prime_measure_cutoff.eqv.exists_base_coordinates_of_galois_stable_line u') (h'.valuation_prime_pow_mul_le.eqv.exists_base_coordinates_of_galois_stable_line u')).2.2
  · beta_reduce
    rw [← top e' (uniform_marginals_and_independence he).2.1]
    exact bilinear_sum_mono h.valuation_prime_pow_mul_le (equivariant_filtration_smul_1 equivariant_valuation_assignment θ) h'.valuation_prime_pow_mul_le.eqv (equivariant_filtration_smul_1 equivariant_valuation_assignment θ).eqv h.le h'.le e e' he
  · rw [PrimeIndexedMeasures.sum_bilinear_columns_mul_transpose, PrimeIndexedMeasures.sum_bilinear_columns_mul_transpose, ← h.neg _ (uniform_marginals_and_independence he).1, ← h'.neg _ (uniform_marginals_and_independence he).2.1]; rfl
end Prod

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n : ℕ}
def residue_coordinate_family_1 (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod (p ^ n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (residue_digits_bijective n)
def exi_101 (c c' : ZMod p) (L L' : characteristic_locus → ZMod (p ^ n)) : characteristic_locus → ZMod (p ^ n) := fun ω =>
  (residue_coordinate_family_1 p n).symm (c • residue_coordinate_family_1 p n (L ω) + c' • residue_coordinate_family_1 p n (L' ω))

theorem digit_equiv_symm_apply (v : Fin n → ZMod p) {i : ℕ} (hi : i < n) : admissible_ray_of_local_bounds p i ((residue_coordinate_family_1 p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((residue_coordinate_family_1 p n).apply_symm_apply v) ⟨i, hi⟩
theorem digit_comp_linear_combination (c c' : ZMod p) (L L' : characteristic_locus → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    admissible_ray_of_local_bounds p i ∘ exi_101 c c' L L' = fun ω => c * admissible_ray_of_local_bounds p i (L ω) + c' * admissible_ray_of_local_bounds p i (L' ω) :=
  funext fun _ => digit_equiv_symm_apply _ hi
theorem uniformization_affine_change {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) {L L' : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 L L')) :
    siegel_uniformization_1 (exi_114 (exi_101 c c' L L') L') :=
  uniform_comp_bijective h (f := fun x => ((residue_coordinate_family_1 p n).symm (c • residue_coordinate_family_1 p n x.1 + c' • residue_coordinate_family_1 p n x.2), x.2))
    (Finite.injective_iff_bijective.1 fun x y e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      replace e₂ : x.2 = y.2 := e₂
      have e₃ := (residue_coordinate_family_1 p n).symm.injective e₁
      rw [e₂, add_left_inj] at e₃
      exact Prod.ext ((residue_coordinate_family_1 p n).injective (smul_right_injective _ hc e₃)) e₂)
theorem finite_group_coordinate_comparison {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {e : characteristic_locus → Γ} {e' : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 e e')) :
    siegel_uniformization_1 (exi_114 e' e) := uniform_comp_bijective h Prod.swap_bijective
theorem uniformization_reduce {L L' : characteristic_locus → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 L L')) {i : ℕ} (hi : i < n) :
    siegel_uniformization_1 (exi_114 (admissible_ray_of_local_bounds p i ∘ L) (admissible_ray_of_local_bounds p i ∘ L')) :=
  let ⟨u, u', ind⟩ := uniform_pair_iff.1 h
  uniform_pair_iff.2 ⟨u.comp (admissible_ray_prime_power hi), u'.comp (admissible_ray_prime_power hi), ind.mono (observable_relation_comp_1 _ _) (observable_relation_comp_1 _ _)⟩
theorem siegel_uniformization_pair {Γ : Type} [Fintype Γ] {e e' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 e e')) :
    siegel_uniformization_1 fun ω (α : Fin 2) => ![e, e'] α ω := by
  convert h.comp (uniform_fibers_of_equiv (finTwoArrowEquiv Γ).symm) using 2 with ω
  funext α
  fin_cases α <;> rfl

variable [W.IsDense] (D : CommonMeasureFamily W) {γ γ' δ δ' : ℕ → ℝ → ℝ≥0} {L L' : characteristic_locus → ZMod (p ^ n)}
theorem indicator_transform_affine {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ')
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) {e e' : characteristic_locus → ZMod p} (he : siegel_uniformization_1 (exi_114 e e')) {c : ZMod p} (hc : c ≠ 0)
    (c' : ZMod p) : D.indicator_transform_at_six γ (fun ω => c * e ω + c' * e' ω) ⊞₂ D.indicator_transform_at_six γ' e' = D.indicator_transform_at_six γ e ⊞₂ D.indicator_transform_at_six γ' e' := by
  obtain ⟨u, u', i⟩ := uniform_pair_iff.1 he
  have sh := Indep.finite_polynomial_system_estimate u i fun _ => Equiv.mulLeft₀ c hc
  have := (D.le hγ hγ' h).local_data_add_nsmul (D.eqv γ hγ) (D.eqv γ' hγ') c'.val (uniform_pair_iff.2 ⟨sh.1, u', sh.2⟩)
  simpa [D.exists_adjoin_coeffs_of_valuation_cover hγ u hc] using this

theorem paired_indicator_transform_estimate (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hγ' : ∀ i, measurable_bounded_on_fundamental_interval p (γ' i)) (h : siegel_uniformization_1 (exi_114 L L')) :
    residue_profile_mem D n γ L ⊞₂ residue_profile_mem D n γ' L' =
      prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => D.indicator_transform_at_six (γ i) (admissible_ray_of_local_bounds p i ∘ L) ⊞₂ D.indicator_transform_at_six (γ' i) (admissible_ray_of_local_bounds p i ∘ L') := by
  have u := h.comp (uniform_fibers_of_equiv (((residue_coordinate_family_1 p n).prodCongr (residue_coordinate_family_1 p n)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm))
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (σ := Fin n ⊕ Fin n)
    (E := Sum.elim (fun i => admissible_ray_of_local_bounds p i ∘ L) fun i => admissible_ray_of_local_bounds p i ∘ L') (by
      convert u using 2 with ω
      funext α
      cases α <;> rfl)
  exact pair_finset_sum flat (fun i hi => mem _ (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i))
    fun i hi => mem _ (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)

theorem residue_profile_add_2 (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hγ' : ∀ i, measurable_bounded_on_fundamental_interval p (γ' i))
    (hle : ∀ i, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ ≤ γ' i μ) (h : siegel_uniformization_1 (exi_114 L L')) {c : ZMod p} (hc : c ≠ 0)
    (c' : ZMod p) : residue_profile_mem D n γ (exi_101 c c' L L') ⊞₂ residue_profile_mem D n γ' L' = residue_profile_mem D n γ L ⊞₂ residue_profile_mem D n γ' L' := by
  rw [paired_indicator_transform_estimate D hγ hγ' h, paired_indicator_transform_estimate D hγ hγ' (uniformization_affine_change hc c' h)]
  refine finset_sum_character_congr_1 fun i hi => ?_
  rw [digit_comp_linear_combination c c' L L' (Finset.mem_range.1 hi)]
  exact indicator_transform_affine D (hγ i) (hγ' i) (hle i) (uniformization_reduce h (Finset.mem_range.1 hi)) hc c'

theorem residue_profile_congr (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hγ' : ∀ i, measurable_bounded_on_fundamental_interval p (γ' i))
    (h : ∀ i < n, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ = γ' i μ) (hL : siegel_uniformization_1 L) : residue_profile_mem D n γ L = residue_profile_mem D n γ' L := by
  refine finset_sum_character_congr_1 fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (admissible_ray_prime_power (Finset.mem_range.1 hi))) ?_
  filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae D.m from D.fundamental_measure_spec.2.1] with μ hμ using h i (Finset.mem_range.1 hi) μ hμ

theorem residue_profile_single {m : ℕ} (hm : m < n) (a : ℝ → ℝ≥0) (hL : siegel_uniformization_1 L) :
    residue_profile_mem D n (fun i => if i = m then a else 0) L = D.indicator_transform_at_six a (admissible_ray_of_local_bounds p m ∘ L) := by
  rw [residue_profile_mem, sum_character_eq_single (Finset.mem_range.2 hm) fun i hi eva_108 => by
    rw [ite_eq_right eva_108, D.exists_bounded_local_ideal_expansion (hL.comp (admissible_ray_prime_power (Finset.mem_range.1 hi)))], ite_eq_left rfl]

theorem residue_profile_zero (hL : siegel_uniformization_1 L) : residue_profile_mem D n 0 L = 0 :=
  finset_sum_character_zero fun _ hi => D.exists_bounded_local_ideal_expansion (hL.comp (admissible_ray_prime_power (Finset.mem_range.1 hi)))

theorem residue_profile_constant (θ : ℝ≥0) (hL : siegel_uniformization_1 L) : residue_profile_mem D n (fun _ _ => θ) L = θ • witt_lift_matrix_condition W L := by
  have one : ∀ _ : ℕ, measurable_bounded_on_fundamental_interval p 1 := fun _ => measurable_bounded_on_fundamental_interval.const 1
  rw [← residue_profile_one (D := D) hL, ← (residue_profile_add_smul one one θ hL).2.1]
  congr 1
  funext i μ
  simp

theorem residue_profile_add_1 (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hγ' : ∀ i, measurable_bounded_on_fundamental_interval p (γ' i)) (hδ : ∀ i, measurable_bounded_on_fundamental_interval p (δ i))
    (prime_measure_eq_3 : ∀ i, measurable_bounded_on_fundamental_interval p (δ' i)) (h : siegel_uniformization_1 (exi_114 L L')) :
    residue_profile_mem D n (γ + δ) L ⊞₂ residue_profile_mem D n (γ' + δ') L' =
      (residue_profile_mem D n γ L ⊞₂ residue_profile_mem D n γ' L') ⊞₂ (residue_profile_mem D n δ L ⊞₂ residue_profile_mem D n δ' L') ∧
    matrix_family_bilinear_form (residue_profile_mem D n γ L ⊞₂ residue_profile_mem D n γ' L') (residue_profile_mem D n δ L ⊞₂ residue_profile_mem D n δ' L') =
      matrix_family_bilinear_form (residue_profile_mem D n γ L) (residue_profile_mem D n δ L) + matrix_family_bilinear_form (residue_profile_mem D n γ' L') (residue_profile_mem D n δ' L') := by
  obtain ⟨u, u', i⟩ := uniform_pair_iff.1 h
  have e := (residue_profile_add_smul (D := D) hγ hδ 1 u).1
  have := polar_cone_of_indep i ((residue_profile_equivariant hγ).preserved_under_nonneg_shift L u) ((residue_profile_equivariant hδ).preserved_under_nonneg_shift L u)
    (e ▸ (residue_profile_equivariant (γ := γ + δ) fun i => (hγ i).add (hδ i)).preserved_under_nonneg_shift L u) ((residue_profile_equivariant (D := D) hγ).eqv.exists_base_coordinates_of_galois_stable_line u)
    ((residue_profile_equivariant (D := D) hδ).eqv.exists_base_coordinates_of_galois_stable_line u) ((residue_profile_equivariant (D := D) hγ').eqv.exists_base_coordinates_of_galois_stable_line u') ((residue_profile_equivariant (D := D) prime_measure_eq_3).eqv.exists_base_coordinates_of_galois_stable_line u')
  exact ⟨by rw [this.2.2, e, (residue_profile_add_smul hγ' prime_measure_eq_3 1 u').1], this.2.1⟩

def weighted_characteristic_integral (D : CommonMeasureFamily W) (γ : ℕ → ℝ → ℝ≥0) (e : characteristic_locus → Fin n → ZMod p) : W.M.F := residue_profile_mem D n γ ((residue_coordinate_family_1 p n).symm ∘ e)

theorem equivariant_weighted_integral (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) : EquivariantFiltrationAssignment (weighted_characteristic_integral (n := n) D γ) :=
  ⟨(residue_profile_equivariant hγ).eqv.comp (uniform_fibers_of_equiv _), fun _ he => (residue_profile_equivariant hγ).preserved_under_nonneg_shift _ (he.comp (uniform_fibers_of_equiv _))⟩

theorem equivariant_pair_of_measurable (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (θ : ℝ≥0) :
    EquivariantFiltrationPair θ (weighted_characteristic_integral (n := n) D (γ ⊓ fun _ _ => θ)) (weighted_characteristic_integral D ((fun _ _ => θ) - γ)) := by
  have hM : ∀ i, measurable_bounded_on_fundamental_interval p ((γ ⊓ fun _ _ => θ) i) := fun i => (hγ i).min measurable_const
  have hP : ∀ i, measurable_bounded_on_fundamental_interval p (((fun _ _ => θ) - γ : ℕ → ℝ → ℝ≥0) i) := fun i => (measurable_bounded_on_fundamental_interval.const θ).fg_adjoin_and_is_transcendence_basis (hγ i).1
  have top : ∀ e : characteristic_locus → Fin n → ZMod p, siegel_uniformization_1 e → residue_profile_mem D n (fun _ _ => θ) ((residue_coordinate_family_1 p n).symm ∘ e) = θ • witt_lift_matrix_condition W e :=
    fun e he => by
      rw [residue_profile_constant D θ (he.comp (uniform_fibers_of_equiv _)),
        valuation_matrix_eq_of_same_fibers (observable_relation_comp_1 e _) fun _ _ h => (residue_coordinate_family_1 p n).symm.injective h]
  refine ⟨equivariant_weighted_integral D hM, equivariant_weighted_integral D hP, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · rw [weighted_characteristic_integral, weighted_characteristic_integral, ← (residue_profile_add_smul hP hM 1 (he.comp (uniform_fibers_of_equiv _))).1, ← top e he]
    congr 1
    funext i μ
    simp [min_comm (γ i μ), tsub_add_min]
  · have := residue_profile_add_2 D (L := (residue_coordinate_family_1 p n).symm ∘ e) (L' := (residue_coordinate_family_1 p n).symm ∘ e') hM (fun _ => measurable_bounded_on_fundamental_interval.const θ)
      (fun _ _ _ => inf_le_right)
      (he.comp (uniform_fibers_of_equiv ((residue_coordinate_family_1 p n).symm.prodCongr (residue_coordinate_family_1 p n).symm))) one_ne_zero 1
    rwa [top e' (uniform_marginals_and_independence he).2.1, show exi_101 1 1 ((residue_coordinate_family_1 p n).symm ∘ e) ((residue_coordinate_family_1 p n).symm ∘ e') =
      (residue_coordinate_family_1 p n).symm ∘ fun ω => e ω + e' ω from funext fun ω => by simp [exi_101]] at this
  · refine finset_sum_character_congr_1 fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [← D.exists_adjoin_coeffs_of_valuation_cover (hM i) ((he.comp (uniform_fibers_of_equiv (residue_coordinate_family_1 p n).symm)).comp (admissible_ray_prime_power hi))
      (neg_ne_zero.2 one_ne_zero)]
    congr 1
    funext ω
    simp [digit_equiv_symm_apply _ hi]

end Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
