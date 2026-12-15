import P.HasPointCoordinates_M99558

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.G
open Ari_102 Ari_102.number_field_zeta_condition
open Ari_102.Pri_101 (BoundedLatticePairs determinant_product_equations RationalUltrascale)

namespace FiniteIndexSets_1
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def FunctionFieldFrameBounds {A : Type} [Zero A] (x : WeightedResidueData dep A) : Prop := x.y = 0 ∧ x.s ≤ x.t ∧ x.AlgebraicCoordinateData

section Fix
variable (s : RationalUltrascale) {A : Type} [Zero A]

theorem frame_bounds_compact_chart (β : FilteredNilpotentGenerators dep) (α : ℝ) : FunctionFieldFrameBounds (RationalUltrascale.compact_chart_density_gluing dep β α : WeightedResidueData dep A) :=
  ⟨rfl, le_rfl, .inl (by simp [RationalUltrascale.compact_chart_density_gluing])⟩

theorem weighted_residue_box_parametrization (β : FilteredNilpotentGenerators dep) : (RationalUltrascale.generator_lattice_pairs dep s β : BoundedLatticePairs (WeightedResidueData dep A)).box_parametrization_principle FunctionFieldFrameBounds :=
  ⟨frame_bounds_compact_chart .., rfl, by simp [Pi.le_def], .inr (by simp)⟩

theorem weighted_residue_specialization {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) (hd : 0 < dep l) (γ : ℝ) :
    FunctionFieldFrameBounds (RationalUltrascale.mat_100 dep s ω γ : WeightedResidueData dep A) := by
  exact ⟨rfl, by simp [RationalUltrascale.mat_100, Pi.le_def], .inr fun e => hl (congrFun e ⟨(l, 0), hd⟩ :)⟩

theorem box_parametrization_of_filtered_generators (β₀ : FilteredNilpotentGenerators dep) : (RationalUltrascale.M dep s : BoundedLatticePairs (WeightedResidueData dep A)).box_parametrization_principle FunctionFieldFrameBounds := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β₀)
  unfold w_arith.G.RationalUltrascale.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · exact (BoundedLatticePairs.box_parametrization_cons_iff ..).2 ⟨weighted_residue_box_parametrization .., List.forall_mem_map.2 fun _ _ => weighted_residue_box_parametrization ..⟩

theorem box_parametrization_of_witt_lift (β₀ : FilteredNilpotentGenerators dep) : (RationalUltrascale.Pol_101 dep s : BoundedLatticePairs (WeightedResidueData dep A)).box_parametrization_principle FunctionFieldFrameBounds :=
  ⟨box_parametrization_of_filtered_generators s β₀, (BoundedLatticePairs.box_principle_fold ..).2 ⟨weighted_residue_specialization s (l := FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β₀) (by simp) (Nat.lt_of_le_of_lt (Nat.zero_le _) β₀.2) 1,
    List.forall_mem_map.2 fun _ _ => frame_bounds_compact_chart ..⟩⟩
end Fix

theorem finite_places_coprime_symm {R : UltrafilterScale} {u v : ℕ → ℕ} (h : (PadicComplexValuation.fin u).places_coprime R (.fin v)) : (PadicComplexValuation.fin v).places_coprime R (.fin u) := by
  show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (v i) (u i)
  exact (show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i) from h).mono fun _ hc => hc.symm

theorem sum_fin_get_eq_map_sum {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sum_fin_get_eq_map_sum F l]; simp

section FlatUltrafilterModel
variable {X : determinant_product_equations} {R : UltrafilterScale} {τ : ι → ℝ≥0} (W : WeightedResidueLattice dep X R τ) (s : RationalUltrascale)

theorem eval_eq_quadratic_remainder {V : Type} (Y : V → ι → prime_measure_index_1) (x : BoundedLatticePairs (SevenIndexConstraint ι V)) :
    W.eval s Y x = x.eval fun a => W.eval s Y (.atom a) := BoundedLatticePairs.eval_bind_2 _ _ _

theorem eval_threshold_atom {V : Type} (Y : V → ι → prime_measure_index_1) (z : V) (T : Finset ι) (θ : ℝ) :
    W.eval s Y (.atom (.t z T θ)) = (RationalUltrascale.M dep s (V := ι → prime_measure_index_1)).eval W.val ⊓
      W.val (RationalUltrascale.mab_100 dep s (Y z) T θ) ⊔ (RationalUltrascale.Pol_101 dep s (V := ι → prime_measure_index_1)).eval W.val := rfl

theorem eval_le_ultrascale_bound {V : Type} (Y : V → ι → prime_measure_index_1) (x : BoundedLatticePairs (SevenIndexConstraint ι V)) :
    W.eval s Y x ≤ (RationalUltrascale.M dep s (V := ι → prime_measure_index_1)).eval W.val := by
  induction x with
  | atom a => cases a <;> exact sup_le inf_le_left inf_le_left
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem nilpotent_generator_matrix_relation (β : FilteredNilpotentGenerators dep) :
    (RationalUltrascale.M dep s (V := ι → prime_measure_index_1)).eval W.val ≤ W.val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold w_arith.G.RationalUltrascale.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · rename_i β' l h
    rw [h] at hm
    have key := (BoundedLatticePairs.le_combined_eval_iff W.val).1
      (le_refl ((BoundedLatticePairs.combine_lattice_pairs (RationalUltrascale.generator_lattice_pairs dep s β') (l.map (RationalUltrascale.generator_lattice_pairs dep s))).eval W.val))
    rcases List.mem_cons.1 hm with rfl | hl
    · exact key.1.trans inf_le_right
    · exact (key.2 _ (List.mem_map_of_mem hl)).trans inf_le_right

theorem eval_relation_le_weight (t : FilteredNilpotentGenerators dep → ℝ≥0) : (RationalUltrascale.M dep s (V := ι → prime_measure_index_1)).eval W.val ≤ W.val ⟨0, 0, t, 0⟩ :=
  W.corner t _ fun β => nilpotent_generator_matrix_relation W s β

theorem eval_mem_tight_box {z} (hz : BoundedAdjointLattice R τ z) {x : BoundedLatticePairs (WeightedResidueData dep (ι → prime_measure_index_1))} (hx : x.box_parametrization_principle FunctionFieldFrameBounds) :
    x.eval W.val ∈ W.Tight z := by
  refine BoundedLatticePairs.box_parametrization_principle.eval_mem_of_sup_inf_closed _ (W.tight_sup_closed z hz) (W.inf_mem_tight z hz) (hx.mono ?_)
  rintro ⟨y, σ, t, β⟩ ⟨rfl, hst, hp⟩
  rw [← W.val_inv z σ t β hz hst]
  exact W.val_mem_of_small_range ⟨z, σ, t, β⟩ hz hp

theorem algebraic_coordinates_of_approximation {z : ι → prime_measure_index_1} {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    (RationalUltrascale.mab_100 dep s z T θ).AlgebraicCoordinateData :=
  .inl fun e => by
    have h1 : (if l ∈ T then (1 : ℝ≥0) else 0) = 0 := congrFun e ⟨(l, 0), hd⟩
    rw [if_pos hl] at h1
    exact one_ne_zero h1

theorem approximation_mem_tight {z : ι → prime_measure_index_1} (hz : BoundedAdjointLattice R τ z) {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    W.val (RationalUltrascale.mab_100 dep s z T θ) ∈ W.Tight z :=
  W.val_mem_of_small_range _ hz (algebraic_coordinates_of_approximation s hl hd θ)

section FiniteRelationWitnesses
variable {W} {u : ℕ → ℕ} {g : ℝ} (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hg : 0 ≤ g)
include hu hg

theorem reindex_sigma_nonpos_1 {S S' : W.𝔏} (h : S ≤ S') : W.reindex_sigma_of_admissible u g S S' ≤ 0 := by
  simpa only [Con_101.ree_100 h, mul_zero] using W.reindexed_sum_le_depth_mul_rel u g S S' hu hg

theorem reindex_sigma_mono_left {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) (S' : W.𝔏) : W.reindex_sigma_of_admissible u g S₁ S' ≤ W.reindex_sigma_of_admissible u g S₂ S' := by
  linarith [W.reindexed_sum_triangle u g S₁ S₂ S' hu hg, reindex_sigma_nonpos_1 hu hg h]

theorem reindex_sigma_antitone (S : W.𝔏) {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) : W.reindex_sigma_of_admissible u g S S₂ ≤ W.reindex_sigma_of_admissible u g S S₁ := by
  linarith [W.reindexed_sum_triangle u g S S₁ S₂ hu hg, reindex_sigma_nonpos_1 hu hg h]
end FiniteRelationWitnesses

theorem affine_relation_depth_bound {V : Type} (Y : V → ι → prime_measure_index_1) (z o : V) {ϖ : ι} (h_linIndep_45 : dep ϖ = 1) (β₀ : FilteredNilpotentGenerators dep)
    (h0 : BoundedAdjointLattice R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (PadicComplexValuation.fin u).AffineRelationSystem R)
    (hd : 0 < (PadicComplexValuation.fin u).depth R) (h2 : 2 * (PadicComplexValuation.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : BoundedAdjointLattice R τ (Y z))
    (e : Y z ϖ = algebraic_relation_of_cofinite_specializations u) :
    W.reindex_sigma_of_admissible u (g * s.N) (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) ≤ 0 := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.period_index_pos.le
  have hϖ : 0 < dep ϖ := by omega
  have h_mem_2543 : ϖ ∈ ({ϖ} : Finset ι) := Finset.mem_singleton_self ϖ
  have steps : W.reindex_sigma_of_admissible u (g * s.N) (W.val (RationalUltrascale.mab_100 dep s (Y z) {ϖ} θ))
      (W.val (RationalUltrascale.mab_100 dep s 0 {ϖ} (g + θ))) ≤ 0 := by
    have := W.con u (g * s.N) (Y z) (fun β => if FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ∈ ({ϖ} : Finset ι) then 1 else 0)
      ((o097893 dep {ϖ} : ℝ) * s.A - θ * s.N) ϖ h_linIndep_45 hu hd h2 hG hz e fun β => by simp only [Finset.mem_singleton]
    rwa [show (o097893 dep {ϖ} : ℝ) * s.A - θ * s.N - g * s.N = o097893 dep {ϖ} * s.A - (g + θ) * s.N by ring] at this
  rw [eval_threshold_atom W s, eval_threshold_atom W s, ho]
  have matrix_family_bounded_sum : ∀ {w}, BoundedAdjointLattice R τ w → (RationalUltrascale.M dep s (V := ι → prime_measure_index_1)).eval W.val ∈ W.Tight w :=
    fun hw => eval_mem_tight_box W hw (box_parametrization_of_filtered_generators s β₀)
  have h_mem_716 : ∀ {w}, BoundedAdjointLattice R τ w → (RationalUltrascale.Pol_101 dep s (V := ι → prime_measure_index_1)).eval W.val ∈ W.Tight w :=
    fun hw => eval_mem_tight_box W hw (box_parametrization_of_witt_lift s β₀)
  set M := (RationalUltrascale.M dep s (V := ι → prime_measure_index_1)).eval W.val
  set O := (RationalUltrascale.Pol_101 dep s (V := ι → prime_measure_index_1)).eval W.val
  set h_loc_18877 := W.val (RationalUltrascale.mab_100 dep s (Y z) {ϖ} θ)
  set Y' := W.val (RationalUltrascale.mab_100 dep s 0 {ϖ} (g + θ))
  have split := W.sup_le_add u _ (Y z) (M ⊓ Y' ⊔ O) hu hG hz (M ⊓ h_loc_18877)
    (W.inf_mem_tight _ hz _ (matrix_family_bounded_sum hz) _ (approximation_mem_tight W s hz h_mem_2543 hϖ θ)) O (h_mem_716 hz)
  have meet := W.inf_le_add u _ 0 (M ⊓ h_loc_18877) hu hG h0 M (matrix_family_bounded_sum h0) Y' (approximation_mem_tight W s h0 h_mem_2543 hϖ _)
  linarith [reindex_sigma_nonpos_1 hu hG (le_sup_right : O ≤ M ⊓ Y' ⊔ O), reindex_sigma_nonpos_1 hu hG (inf_le_left : M ⊓ h_loc_18877 ≤ M),
    reindex_sigma_antitone hu hG (M ⊓ h_loc_18877) (le_sup_left : M ⊓ Y' ≤ M ⊓ Y' ⊔ O),
    reindex_sigma_mono_left hu hG (inf_le_right : M ⊓ h_loc_18877 ≤ h_loc_18877) Y']

theorem exists_alg_closed_valuation_extension {V : Type} (Y : V → ι → prime_measure_index_1) (z o : V) {ϖ : ι} (h_linIndep_45 : dep ϖ = 1) (β₀ : FilteredNilpotentGenerators dep)
    (h0 : BoundedAdjointLattice R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (PadicComplexValuation.fin u).AffineRelationSystem R)
    (hd : 0 < (PadicComplexValuation.fin u).depth R) (h2 : 2 * (PadicComplexValuation.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : BoundedAdjointLattice R τ (Y z))
    (e : Y z ϖ = algebraic_relation_of_cofinite_specializations u) {S P K : W.𝔏} (eval_annihilator_eq_zero_iff : P ∈ W.Tight 0)
    (h_mem_716 : W.eval s Y (.atom (.t o {ϖ} (g + θ))) ∈ W.Tight 0)
    (ArithmeticAnalyticParametrization : P ⊓ W.eval s Y (.atom (.t o {ϖ} (g + θ))) ≤ K) :
    W.reindex_sigma_of_admissible u (g * s.N) S K ≤
      (PadicComplexValuation.fin u).depth R * (g * s.N) * (Con_101.rel S P + Con_101.rel S (W.eval s Y (.atom (.t z {ϖ} θ)))) := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.period_index_pos.le
  have con := affine_relation_depth_bound W s Y z o h_linIndep_45 β₀ h0 ho θ hu hd h2 hg hz e
  linarith [reindex_sigma_antitone hu hG S ArithmeticAnalyticParametrization, W.inf_le_add u _ 0 S hu hG h0 P eval_annihilator_eq_zero_iff _ h_mem_716, W.reindexed_sum_le_depth_mul_rel u _ S P hu hG,
    W.reindexed_sum_triangle u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) hu hG,
    W.reindexed_sum_le_depth_mul_rel u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) hu hG]
end FlatUltrafilterModel
end FiniteIndexSets_1

theorem determinant_system_condition_holds (X : determinant_product_equations) : determinant_system_condition X := by
  intro R ι _ _ dep τ W s k V Y o small r eva_108 h_linIndep_45 hτ hadm h_mem_1528 h_loc_18716 hS hK hω mat_106 hlo_148
  have h_loc_1795 : ∀ l, 0 < dep l := fun l => (h_linIndep_45 l).1
  obtain ⟨l₀⟩ := eva_108
  have β₀ : FilteredNilpotentGenerators dep := ⟨(l₀, 0), h_loc_1795 l₀⟩
  have h0 : BoundedAdjointLattice R τ 0 := by rw [← h_mem_1528]; exact hadm o
  have hN := s.period_index_pos
  have h_loc_24011 : ∀ a : SevenIndexConstraint ι V, a.AffineRelationSystem k → a.GeneratedFunctionAlgebra small → W.eval s Y (.atom a) ∈ W.Tight 0 := by
    rintro (⟨v, T, θ⟩ | ⟨ω, γ⟩) ok combine_arithmetic_bounds
    · obtain ⟨⟨l, hl⟩, -, -⟩ := ok
      rw [FiniteIndexSets_1.eval_threshold_atom W s]
      exact W.tight_sup_closed 0 h0 _ (W.inf_mem_tight 0 h0 _ (FiniteIndexSets_1.eval_mem_tight_box W h0 (FiniteIndexSets_1.box_parametrization_of_filtered_generators s β₀)) _
        (W.val_mem_zero (RationalUltrascale.mab_100 dep s (Y v) T θ) (h_loc_18716 v combine_arithmetic_bounds) (FiniteIndexSets_1.algebraic_coordinates_of_approximation s hl (h_loc_1795 l) θ))) _
        (FiniteIndexSets_1.eval_mem_tight_box W h0 (FiniteIndexSets_1.box_parametrization_of_witt_lift s β₀))
    · obtain ⟨-, ⟨l, hl⟩, -, -⟩ := ok
      have hlo_200 : ω l ≠ 0 := fun e => by rw [e] at hl; norm_num at hl
      exact FiniteIndexSets_1.eval_mem_tight_box W h0 (x := RationalUltrascale.S dep s (map_weierstrass_point Y (.c ω γ)))
        ⟨⟨FiniteIndexSets_1.box_parametrization_of_filtered_generators s β₀, FiniteIndexSets_1.weighted_residue_specialization s hlo_200 (h_loc_1795 l) γ⟩, FiniteIndexSets_1.box_parametrization_of_witt_lift s β₀⟩
  have mem_103 : ∀ x : BoundedLatticePairs (SevenIndexConstraint ι V), x.box_parametrization_principle (fun a => a.AffineRelationSystem k ∧ a.GeneratedFunctionAlgebra small) → W.eval s Y x ∈ W.Tight 0 :=
    fun x hx => by
      rw [FiniteIndexSets_1.eval_eq_quadratic_remainder W s Y x]
      exact BoundedLatticePairs.box_parametrization_principle.eval_mem_of_sup_inf_closed _ (W.tight_sup_closed 0 h0) (W.inf_mem_tight 0 h0) (hx.mono fun a ha => h_loc_24011 a ha.1 ha.2)
  obtain ⟨hKc, h_le_477⟩ := (BoundedLatticePairs.box_principle_fold _ _ _).1 hK
  obtain ⟨-, ⟨h_arg_12110, h_loc_15007⟩, h_ne_zero_669, -⟩ := hKc.1
  have nonzero_separator_spec : r.ω ≠ 0 := fun e => by rw [e] at h_loc_15007; norm_num at h_loc_15007
  obtain ⟨⟨h_le_7708, h_loc_4601⟩, -, -⟩ := hS
  have hz := hadm r.z
  have residue_parameter_endomorphism : W.eval s Y r.S ∈ W.Tight (Y r.z) := by
    show W.eval s Y (.atom (.t r.z r.T r.θ)) ∈ _
    rw [FiniteIndexSets_1.eval_threshold_atom W s]
    exact W.tight_sup_closed _ hz _ (W.inf_mem_tight _ hz _ (FiniteIndexSets_1.eval_mem_tight_box W hz (FiniteIndexSets_1.box_parametrization_of_filtered_generators s β₀)) _
      (FiniteIndexSets_1.approximation_mem_tight W s hz h_loc_4601 (h_loc_1795 h_le_7708) _)) _ (FiniteIndexSets_1.eval_mem_tight_box W hz (FiniteIndexSets_1.box_parametrization_of_witt_lift s β₀))
  have hsup := (BoundedLatticePairs.fold_eval_le_iff (fun a => W.eval s Y (.atom a)) (x₀ := BoundedLatticePairs.atom (SevenIndexConstraint.c r.ω r.γ))
    (l := r.pl.map fun f => f.P ⊓ BoundedLatticePairs.atom (SevenIndexConstraint.t o {f.ϖ} (f.g + r.θ)))
    (b := (r.K o).eval fun a => W.eval s Y (.atom a))).1 le_rfl
  have hc : W.eval s Y (.atom (.c r.ω r.γ)) ≤ W.eval s Y (r.K o) := by
    rw [FiniteIndexSets_1.eval_eq_quadratic_remainder W s Y (r.K o)]
    exact hsup.1
  have h_loc_485 : (W.eval s Y r.S ⊔ W.eval s Y (r.K o)) ⊓ W.val ⟨0, 0, fun β => r.ω (FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β), r.γ * s.N⟩ ≤
      W.eval s Y (r.K o) :=
    ((inf_le_inf_right _ (sup_le (FiniteIndexSets_1.eval_le_ultrascale_bound W s Y _) (FiniteIndexSets_1.eval_le_ultrascale_bound W s Y _))).trans
      (le_sup_left : _ ≤ W.eval s Y (.atom (.c r.ω r.γ)))).trans hc
  have disjoint_span_image_1 : Pairwise fun f f' : Fin r.pl.length =>
      (PadicComplexValuation.fin (residue_index_sequence Y r.z r.pl[f].ϖ)).places_coprime R (.fin (residue_index_sequence Y r.z r.pl[f'].ϖ)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_getElem.1 hlo_148 i j i.2 j.2 h
    · exact FiniteIndexSets_1.finite_places_coprime_symm (List.pairwise_iff_getElem.1 hlo_148 j i j.2 i.2 h)
  have L := W.pairwise_independent_family_bound (κ := Fin r.pl.length) (fun f => residue_index_sequence Y r.z r.pl[f].ϖ)
    (fun f => r.pl[f].g * s.N) (Y r.z) r.ω (r.γ * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o))
    (fun f => ⟨(mat_106 _ (List.getElem_mem f.2)).2.2.2.1, mul_nonneg (mat_106 _ (List.getElem_mem f.2)).2.1 hN.le⟩)
    disjoint_span_image_1 hz hω nonzero_separator_spec (mul_nonneg h_ne_zero_669 hN.le) residue_parameter_endomorphism (mem_103 _ hK)
    ((FiniteIndexSets_1.eval_le_ultrascale_bound W s Y _).trans (FiniteIndexSets_1.eval_relation_le_weight W s _)) h_loc_485
  have exists_finsupp_finite_place_exponents : ∀ f : Fin r.pl.length, W.reindex_sigma_of_admissible (residue_index_sequence Y r.z r.pl[f].ϖ) (r.pl[f].g * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (PadicComplexValuation.fin (residue_index_sequence Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) *
        (Con_101.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          Con_101.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) := by
    intro f
    have mem : r.pl[f] ∈ r.pl := List.getElem_mem f.2
    obtain ⟨exists_normalized_moment_derivative, hg, hpos, h_loc_2816, h_mem_1749, h2⟩ := mat_106 _ mem
    have h_loc_11310 := h_le_477 _ (List.mem_map_of_mem mem)
    have e : Y r.z r.pl[f].ϖ = algebraic_relation_of_cofinite_specializations (residue_index_sequence Y r.z r.pl[f].ϖ) :=
      funext fun i => (Int.toNat_of_nonneg (hpos i).le).symm
    have ArithmeticAnalyticParametrization : W.eval s Y r.pl[f].P ⊓ W.eval s Y (.atom (.t o {r.pl[f].ϖ} (r.pl[f].g + r.θ))) ≤ W.eval s Y (r.K o) := by
      rw [FiniteIndexSets_1.eval_eq_quadratic_remainder W s Y r.pl[f].P, FiniteIndexSets_1.eval_eq_quadratic_remainder W s Y (r.K o)]
      exact hsup.2 _ (List.mem_map_of_mem mem)
    exact FiniteIndexSets_1.exists_alg_closed_valuation_extension W s Y r.z o exists_normalized_moment_derivative β₀ h0 h_mem_1528 r.θ h_loc_2816 h_mem_1749 h2 hg hz e (mem_103 _ h_loc_11310.1) (mem_103 _ h_loc_11310.2) ArithmeticAnalyticParametrization
  have L2 := L.trans (Finset.sum_le_sum fun f _ => exists_finsupp_finite_place_exponents f)
  have e1 : ∑ f : Fin r.pl.length, (PadicComplexValuation.fin (residue_index_sequence Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) =
      (r.pl.map fun f => (PadicComplexValuation.fin (residue_index_sequence Y r.z f.ϖ)).depth R * f.g).sum * s.N := by
    rw [← FiniteIndexSets_1.sum_fin_get_eq_map_sum (fun f => (PadicComplexValuation.fin (residue_index_sequence Y r.z f.ϖ)).depth R * f.g) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  have e2 : ∑ f : Fin r.pl.length, (PadicComplexValuation.fin (residue_index_sequence Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) *
        (Con_101.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          Con_101.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) =
      (r.pl.map fun f => (PadicComplexValuation.fin (residue_index_sequence Y r.z f.ϖ)).depth R * f.g *
        (Con_101.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          Con_101.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N := by
    rw [← FiniteIndexSets_1.sum_fin_get_eq_map_sum (fun f => (PadicComplexValuation.fin (residue_index_sequence Y r.z f.ϖ)).depth R * f.g *
        (Con_101.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          Con_101.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [e1, e2] at L2
  refine le_of_mul_le_mul_right ?_ hN
  linarith

end w_arith.G
