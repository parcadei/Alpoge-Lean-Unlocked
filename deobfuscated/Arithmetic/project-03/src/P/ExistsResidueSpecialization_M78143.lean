module

public import P.ObservableRelationPrimePowerZeroOne_M54683

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
open MetricCone

variable {Γ Δ Θ : Type}

theorem observable_relation_pair_1 {Γ' : Type} {A : characteristic_locus → Γ} {B : characteristic_locus → Δ} {Z : characteristic_locus → Γ'} (hA : observable_relation A Z) (hB : observable_relation B Z) :
    observable_relation (exi_114 A B) Z := fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)

theorem polar_cone_parameter_comparison {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {A : characteristic_locus → Γ} {B : characteristic_locus → Δ} {Z : characteristic_locus → Θ}
    (hA : Indep A (exi_114 B Z)) (hB : Indep B Z) {a b y d : W.M.F} (nonarchimedean_sum_le_one_mul : mem_polar_cone_1 a) (fa : bou_100 A a) (nb : mem_polar_cone_1 b)
    (fb : bou_100 B b) (exists_map_of_commuting_action : bou_100 Z y) (fd : bou_100 Z d) : (a ⊞₂ b) ⊞₂ (y ⊞₂ d) = (a ⊞₂ y) ⊞₂ (b ⊞₂ d) := by
  have h_loc_14024 : bou_100 (exi_114 B Z) b := fb.mono observable_relation_prime_power_zero_one
  have h_loc_5030 : bou_100 (exi_114 B Z) y := exists_map_of_commuting_action.mono coordinate_pair_relation
  have h_finite_64 : bou_100 (exi_114 B Z) d := fd.mono coordinate_pair_relation
  rw [← (indep_dist_and_assoc hA nonarchimedean_sum_le_one_mul fa h_loc_14024 (exists_uniform_witt_bound_1 h_loc_5030 h_finite_64)).2, ← (indep_dist_and_assoc hA nonarchimedean_sum_le_one_mul fa h_loc_5030 (exists_uniform_witt_bound_1 h_loc_14024 h_finite_64)).2,
    binary_sum_comm y (b ⊞₂ d), ← (indep_dist_and_assoc hB nb fb fd exists_map_of_commuting_action).2, binary_sum_comm d]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : Tow_100 W n lam η}
  {j : ℕ} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

abbrev projective_residue_value (T : Tow_100 W n lam η) (j : ℕ) (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  T.q j (homogeneous_gluing_base_change E₁ E₂ s) ⊞₂ nonnegative_scale_3 η lam • T.G j E₂

omit [Fact p.Prime] in
theorem indep_base_change {Z : characteristic_locus → Θ} (h₁ : siegel_uniformization_1 E₁) (hi : Indep E₁ (exi_114 E₂ Z)) (s : ℤ) :
    siegel_uniformization_1 (homogeneous_gluing_base_change E₁ E₂ s) ∧ Indep (homogeneous_gluing_base_change E₁ E₂ s) (exi_114 E₂ Z) :=
  hi.finite_polynomial_system_estimate h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)

theorem uniformization_shear_3 (h : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : ℤ) : siegel_uniformization_1 (exi_114 (homogeneous_gluing_base_change E₁ E₂ s) E₂) := by
  obtain ⟨h₁, h₂, hi⟩ := uniform_pair_iff.1 h
  obtain ⟨u, i⟩ := indep_base_change h₁ (hi.mono random_variable_relation_refl (observable_relation_pair_1 random_variable_relation_refl random_variable_relation_refl)) s
  exact uniform_pair_iff.2 ⟨u, h₂, i.mono random_variable_relation_refl observable_relation_prime_power_zero_one⟩

theorem projective_residue_bounded (hj : j < n) (h : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : ℤ) :
    mem_polar_cone_1 (projective_residue_value T j E₁ E₂ s) ∧ bou_100 (exi_114 E₁ E₂) (projective_residue_value T j E₁ E₂ s) := by
  obtain ⟨u, h₂, i⟩ := uniform_pair_iff.1 (uniformization_shear_3 h s)
  have projective_realization_bound := (T.transfer_eq j hj).eqv.exists_base_coordinates_of_galois_stable_line u
  have evaluate_relation_family := bounded_and_zero_smul ((T.equivariant_filtration_of_le j hj.le).eqv.exists_base_coordinates_of_galois_stable_line h₂) (nonnegative_scale_3 η lam)
  refine ⟨(indep_sum_polar_properties i ((T.transfer_eq j hj).preserved_under_nonneg_shift _ u) projective_realization_bound evaluate_relation_family).2 (((T.equivariant_filtration_of_le j hj.le).preserved_under_nonneg_shift _ h₂).smul _),
    exists_uniform_witt_bound_1 (projective_realization_bound.mono fun _ _ e => ?_) (evaluate_relation_family.mono coordinate_pair_relation)⟩
  simp only [homogeneous_gluing_base_change, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (characteristic_locus → ZMod q) → W.M.F} {X : characteristic_locus → ZMod q} {Z : characteristic_locus → Θ}

abbrev exists_residue_specialization (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))

theorem independence_uniformization_transfer (hj : j < n) (h : HomogeneousMonomialCircuit T j δ yo) (hX : siegel_uniformization_1 X) (hi : Indep X Z) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E)
    (even_coordinate_form : observable_relation E Z) (h₁ : siegel_uniformization_1 E₁) (h₂ : siegel_uniformization_1 E₂) (i₁ : Indep E₁ (exi_114 E₂ (exi_114 X Z))) (i₂ : Indep E₂ (exi_114 X Z))
    {g : residue_coordinate_space} (g₁ : prime_power_lift_condition_reindex g E₁ = fun ω => E₁ ω + exists_residue_specialization p n (X ω)) (g₂ : prime_power_lift_condition_reindex g E₂ = fun ω => E₂ ω + E ω)
    (coordinate_directional_data : prime_power_lift_condition_reindex g (exi_114 X Z) = exi_114 X Z) (s : ℤ) (f : Θ → ℤ) {τ κ : ℝ}
    (wrap : thi_100 (fun ω => exists_residue_specialization p n (X ω) + s * E ω ≠ exists_residue_specialization p n (valuation_of_directional_difference X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', siegel_uniformization_1 L → siegel_uniformization_1 L' → thi_100 (fun ω => L ω ≠ L' ω) ≤ τ → dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (projective_residue_value T j E₁ E₂ s ⊞₂ (yo (valuation_of_directional_difference X fun ω => f (Z ω)) ⊞₂ nonnegative_scale_3 η lam • T.G j E)))
      (projective_residue_value T j E₁ E₂ s ⊞₂ (yo (valuation_of_directional_difference X fun ω => f (Z ω)) ⊞₂ nonnegative_scale_3 η lam • T.G j E)) ≤ δ + κ := by
  obtain ⟨hV, -⟩ := exists_independent_directional_difference hX hi f
  obtain ⟨hL, iL⟩ := indep_base_change h₁ i₁ s
  set V := valuation_of_directional_difference X fun ω => f (Z ω)
  have definable_iterate_growth_bounds : observable_relation V (exi_114 X Z) := directional_difference_relation f
  have h_loc_19428 : observable_relation E (exi_114 X Z) := fun _ _ e => even_coordinate_form _ _ (Prod.mk.inj e).2
  have tuple_closure_hom : Indep (homogeneous_gluing_base_change E₁ E₂ s) V := iL.mono random_variable_relation_refl fun _ _ e => definable_iterate_growth_bounds _ _ (Prod.mk.inj e).2
  have q := T.transfer_eq j hj
  have G := T.equivariant_filtration_of_le j hj.le
  have exists_map_of_commuting_action : bou_100 (exi_114 X Z) (yo V) := (h.eqv.exists_base_coordinates_of_galois_stable_line hV).mono definable_iterate_growth_bounds
  have fd : bou_100 (exi_114 X Z) (nonnegative_scale_3 η lam • T.G j E) := bounded_and_zero_smul ((G.eqv.exists_base_coordinates_of_galois_stable_line hE).mono h_loc_19428) _
  have flat := (T.le_refl_1 j hj.le).smul (nonnegative_scale_3 η lam) E₂ E (uniform_pair_iff.2 ⟨h₂, hE, i₂.mono random_variable_relation_refl h_loc_19428⟩)
  rw [polar_cone_parameter_comparison iL i₂ (q.preserved_under_nonneg_shift _ hL) (q.eqv.exists_base_coordinates_of_galois_stable_line hL) ((G.preserved_under_nonneg_shift _ h₂).smul _) (bounded_and_zero_smul (G.eqv.exists_base_coordinates_of_galois_stable_line h₂) _) exists_map_of_commuting_action fd,
    smul_box_add, smul_box_add, smul_box_add, exists_map_of_commuting_action g coordinate_directional_data, fd g coordinate_directional_data, q.eqv g _ hL, smul_comm g, G.eqv g _ h₂, g₂, flat]
  refine (dist_translate_scaled_sum _ _ _ _).trans ?_
  have shift := h.exi_145 V hV _ hL tuple_closure_hom
  have hL' : siegel_uniformization_1 fun ω => homogeneous_gluing_base_change E₁ E₂ s ω + exists_residue_specialization p n (V ω) := (tuple_closure_hom.finite_polynomial_system_estimate hL fun c => Equiv.addRight (exists_residue_specialization p n c)).1
  have mab_100 := mod _ _ (hL.prime_power_lift_condition_reindex g) hL' (le_of_eq_of_le (congrArg thi_100 (funext fun ω => ?_)) wrap)
  · have exi_200 := dist_translate_scaled_sum (T.q j (prime_power_lift_condition_reindex g (homogeneous_gluing_base_change E₁ E₂ s))) (yo V) (T.q j fun ω => homogeneous_gluing_base_change E₁ E₂ s ω + exists_residue_specialization p n (V ω)) (yo V)
    rw [dist_self] at exi_200 ⊢
    linarith [dist_triangle (T.q j (prime_power_lift_condition_reindex g (homogeneous_gluing_base_change E₁ E₂ s)) ⊞₂ yo V)
      ((T.q j fun ω => homogeneous_gluing_base_change E₁ E₂ s ω + exists_residue_specialization p n (V ω)) ⊞₂ yo V) (T.q j (homogeneous_gluing_base_change E₁ E₂ s) ⊞₂ yo V)]
  · have e₁ : E₁ (g.1.symm ω) = E₁ ω + exists_residue_specialization p n (X ω) := congrFun g₁ ω
    have e₂ : E₂ (g.1.symm ω) = E₂ ω + E ω := congrFun g₂ ω
    have e : prime_power_lift_condition_reindex g (homogeneous_gluing_base_change E₁ E₂ s) ω = homogeneous_gluing_base_change E₁ E₂ s ω + (exists_residue_specialization p n (X ω) + s * E ω) := by
      simp only [homogeneous_gluing_base_change, Function.comp, e₁, e₂]
      ring
    rw [e, ne_eq, add_right_inj]

omit [NeZero q] in
theorem residue_approximation_invariance (hj : j < n) (h₁ : siegel_uniformization_1 E₁) (h₂ : siegel_uniformization_1 E₂) (i₁ : Indep E₁ (exi_114 E₂ (exi_114 X Z)))
    (i₂ : Indep E₂ (exi_114 X Z)) {g : residue_coordinate_space} (g₁ : prime_power_lift_condition_reindex g E₁ = fun ω => E₁ ω + exists_residue_specialization p n (X ω)) (coordinate_variable : prime_power_lift_condition_reindex g X = X)
    {u : W.M.F} (hu : bou_100 (exi_114 X Z) u) :
    dist (T.q j (fun ω => E₁ ω + exists_residue_specialization p n (X ω)) ⊞₂ filtration_level_condition_bounded_filtration_map X u) (T.q j E₁ ⊞₂ filtration_level_condition_bounded_filtration_map X u) ≤
      dist (g • (projective_residue_value T j E₁ E₂ 0 ⊞₂ u)) (projective_residue_value T j E₁ E₂ 0 ⊞₂ u) := by
  have q := T.transfer_eq j hj
  have G := T.equivariant_filtration_of_le j hj.le
  have evaluate_relation_family : bou_100 E₂ (nonnegative_scale_3 η lam • T.G j E₂) := bounded_and_zero_smul (G.eqv.exists_base_coordinates_of_galois_stable_line h₂) _
  have zero : homogeneous_gluing_base_change E₁ E₂ 0 = E₁ := funext fun ω => by simp [homogeneous_gluing_base_change]
  have h_loc_4134 : prime_power_lift_condition_reindex g (exi_114 E₁ X) = exi_114 (fun ω => E₁ ω + exists_residue_specialization p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun coordinate_variable ω)
  have proj := bounded_filtration_displacement_le (g := g) (Z := exi_114 E₁ X) (h_loc_4134 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ (congrArg _ e₂.symm)))) e₂) (h_loc_4134 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (congrArg₂ _ e₁ (congrArg _ e₂)) e₂) (projective_residue_value T j E₁ E₂ 0 ⊞₂ u)
  refine le_of_eq_of_le ?_ proj
  rw [projective_residue_value, zero, ← (indep_dist_and_assoc i₁ (q.preserved_under_nonneg_shift _ h₁) (q.eqv.exists_base_coordinates_of_galois_stable_line h₁) (evaluate_relation_family.mono observable_relation_prime_power_zero_one) (hu.mono coordinate_pair_relation)).2,
    polar_pair_parameter_bound i₁ i₂ observable_relation_prime_power_zero_one (q.preserved_under_nonneg_shift _ h₁) (q.eqv.exists_base_coordinates_of_galois_stable_line h₁) ((G.preserved_under_nonneg_shift _ h₂).smul _) evaluate_relation_family hu, smul_box_add, q.eqv g _ h₁, g₁,
    bounded_filtration_map_mem X u g coordinate_variable]

theorem rank_preserving_evaluation_sum (hj : j < n) (h : HomogeneousMonomialCircuit T j δ yo) (hX : siegel_uniformization_1 X) (hi : Indep X Z) {ε : Θ → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ) (f : ι → Θ → ℤ) {y : W.M.F}
    {L : RankPreservingEvaluation W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i) {ϑ R τ τ' κ D : ℝ}
    {u : W.M.F} (hu : bou_100 (exi_114 X Z) u)
    (hs : finite_lattice_configuration L ν ϑ R τ D (exi_114 X Z) (fun i => yo (valuation_of_directional_difference X fun ω => f i (Z ω)) ⊞₂ y) u)
    (hy : dist y (nonnegative_scale_3 η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, siegel_uniformization_1 (exi_114 E₁ E₂) → dist (projective_residue_value T j E₁ E₂ s) ((projective_residue_value T j E₁ E₂ s).prime_weight_bound_of_uniform_estimate a) ≤ τ)
    (has_100 : ∀ E₁ E₂, siegel_uniformization_1 (exi_114 E₁ E₂) → ∃ χ : Mri_100 L.S, filtration_level_condition χ R ∧ L.filtration_mass χ ≠ ∞ ∧ ϑ * (L.filtration_mass χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.eval_bind_1 (s : AlgebraicClosure (ZMod p)) χ) (projective_residue_value T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, thi_100 (fun ω => exists_residue_specialization p n (X ω) + c i * ε (Z ω) ≠ exists_residue_specialization p n (valuation_of_directional_difference X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', siegel_uniformization_1 L → siegel_uniformization_1 L' → thi_100 (fun ω => L ω ≠ L' ω) ≤ τ' → dist (T.q j L) (T.q j L') ≤ κ)
    (X' : characteristic_locus → ZMod q) (hX' : siegel_uniformization_1 X') :
    finite_group_approximation_condition (δ + κ + 4 * τ + D) (T.q j) X' (exists_residue_specialization p n) (transport_along_observable X (filtration_level_condition_bounded_filtration_map X u) X') := by
  obtain ⟨E₂, h₂, i₂⟩ := exists_independent_subset_rank_bound (ZMod (p ^ n)) (hX.1.exi_114 hi.2.1)
  obtain ⟨E₁, h₁, i₁⟩ := exists_independent_subset_rank_bound (ZMod (p ^ n)) (h₂.1.exi_114 i₂.2.1)
  have h₁₂ : siegel_uniformization_1 (exi_114 E₁ E₂) := uniform_pair_iff.2 ⟨h₁, h₂, i₁.mono random_variable_relation_refl observable_relation_prime_power_zero_one⟩
  have i₁₂ := (i₁.indep_pair_reassoc i₂).1
  obtain ⟨g, pow_mul_pow_mem, coordinate_directional_data⟩ := exists_reindex_of_indep h₁₂ i₁₂ fun z => Equiv.addRight (exists_residue_specialization p n z.1, ε z.2)
  have g₁ : prime_power_lift_condition_reindex g E₁ = fun ω => E₁ ω + exists_residue_specialization p n (X ω) := congrArg (Prod.fst ∘ ·) pow_mul_pow_mem
  have g₂ : prime_power_lift_condition_reindex g E₂ = fun ω => E₂ ω + ε (Z ω) := congrArg (Prod.snd ∘ ·) pow_mul_pow_mem
  obtain ⟨χ, range, fin, dg, mab_100⟩ := has_100 E₁ E₂ h₁₂
  have exists_full_root_presentation := hs (exi_114 E₁ E₂) (fun i => projective_residue_value T j E₁ E₂ (c i)) (fun i => (projective_residue_value T j E₁ E₂ (c i)).prime_weight_bound_of_uniform_estimate a)
    (projective_residue_value T j E₁ E₂ 0) χ g (δ + κ + 4 * τ) h₁₂ i₁₂ (fun i => ⟨(projective_residue_bounded hj h₁₂ _).1, (projective_residue_bounded hj h₁₂ _).2,
      (filtration_level_of_weight_bound a _).mono ha, dist_comm _ _ |>.trans_le (clip E₁ E₂ _ h₁₂)⟩) (projective_residue_bounded hj h₁₂ 0).1
    (projective_residue_bounded hj h₁₂ 0).2 range fin dg (fun i => hν i ▸ mab_100 (c i)) (by simpa using mab_100 0) fun i => by
      set v := yo (valuation_of_directional_difference X fun ω => f i (Z ω))
      have inner := dist_translate_scaled_sum v y v (nonnegative_scale_3 η lam • T.G j fun ω => ε (Z ω))
      have paired_bounds_of_iterate_le := dist_translate_scaled_sum ((projective_residue_value T j E₁ E₂ (c i)).prime_weight_bound_of_uniform_estimate a) (v ⊞₂ y) (projective_residue_value T j E₁ E₂ (c i))
        (v ⊞₂ nonnegative_scale_3 η lam • T.G j fun ω => ε (Z ω))
      rw [dist_self] at inner
      rw [dist_comm (Mri_100.prime_weight_bound_of_uniform_estimate _ _)] at paired_bounds_of_iterate_le
      linarith [displacement_le_add_twice_dist g ((projective_residue_value T j E₁ E₂ (c i)).prime_weight_bound_of_uniform_estimate a ⊞₂ (v ⊞₂ y))
        (projective_residue_value T j E₁ E₂ (c i) ⊞₂ (v ⊞₂ nonnegative_scale_3 η lam • T.G j fun ω => ε (Z ω))), clip E₁ E₂ (c i) h₁₂,
        independence_uniformization_transfer hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂ coordinate_directional_data (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := equivariant_extension_spec hX (bounded_filtration_map_mem X u)
  refine translated_pair_dist_bound (T.transfer_eq j hj).eqv eqv (E := E₁) (X := X) (uniform_pair_iff.2 ⟨h₁, hX, i₁.mono random_variable_relation_refl
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩) ?_ X' hX'
  rw [self]
  exact (residue_approximation_invariance hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) coordinate_directional_data) hu).trans exists_full_root_presentation

end Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
