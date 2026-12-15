module

public import P.ExistsHomogeneousOfBoundedPolynomial_M96762
import P.SumCharacterMap_M52599

@[expose] public section

open Filter
open scoped NNReal BigOperators Matrix
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {ι : ℕ ↪ ℕ} {g g' : fib_100 p j} {d : ℕ} {s s' : Finset ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem sum_assignment_terms {q : ℕ} (a : ℕ →₀ ZMod q) (ω : characteristic_locus) :
    gram_form_eq_quadratic_of_sum q ι a ω = Finsupp.linearCombination (ZMod q) (fun l => exists_geometric_bound_of_generators q (ι l) ω) a := rfl

theorem linear_independent_finitary_images {R : Type} [CommRing R] (g : finitary_linear_group R) (s : Finset ℕ) :
    LinearIndependent R fun l : s => g.1 (Finsupp.single l 1) := by
  have all := (Finsupp.linearIndependent_single_one R ℕ).map' g.1.toLinearMap g.1.ker
  exact all.comp (fun l : s => l.1) Subtype.val_injective

theorem projective_matrix_descent {R : Type} [CommRing R] [Nontrivial R] {g g' : finitary_linear_group R}
    (e : Submodule.span R ((fun l => g.1 (Finsupp.single l 1)) '' s) =
      Submodule.span R ((fun l => g'.1 (Finsupp.single l 1)) '' s')) : ∃ (i : s ≃ s') (M : Matrix s s R),
      IsUnit M ∧ ∀ α, g'.1 (Finsupp.single (i α) 1) = ∑ β, M α β • g.1 (Finsupp.single β 1) := by
  rw [Set.image_eq_range, Set.image_eq_range] at e
  let b := Module.Basis.span (linear_independent_finitary_images g s)
  let b' := (Module.Basis.span (linear_independent_finitary_images g' s')).map (LinearEquiv.ofEq _ _ e.symm)
  let c := b'.reindex (b.indexEquiv b').symm
  refine ⟨b.indexEquiv b', (b.toMatrix c)ᵀ, ?_, fun α => ?_⟩
  · have := b.invertibleToMatrix c
    exact (Matrix.isUnit_transpose _).2 (isUnit_of_invertible _)
  · have := congrArg Subtype.val (b.sum_toMatrix_smul_self c α)
    simpa [b, b', c] using this.symm

theorem generated_orbit_image_bound (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g '' Finset.range d) =
    Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq (1 : fib_100 p j) '' Finset.range d) := by
  set N := Finsupp.supported (ZMod (p ^ (j + 1))) (ZMod (p ^ (j + 1))) (Finset.range d : Set ℕ)
  have one : Submodule.span _ (exists_fraction_of_adjoin_eq (1 : fib_100 p j) '' Finset.range d) = N := (Finsupp.supported_eq_span_single _ _).symm
  have map : Submodule.span _ (exists_fraction_of_adjoin_eq g '' Finset.range d) = N.map g.1.toLinearMap := by
    rw [← one, Submodule.map_span, Set.image_image]
    rfl
  have le : N.map g.1.toLinearMap ≤ N := by
    rw [← map, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact Finset.coe_subset.2 (hg.2 l (by simpa using hl))
  have fin : (N : Set (weighted_polynomial_submodule_of_lattice_pairs p j)).Finite := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp _).symm.toEquiv
  have maps : Set.MapsTo g.1 N N := fun a ha => le ⟨a, ha, rfl⟩
  rw [map, one]
  exact le_antisymm le ((fin.injOn_iff_bijOn_of_mapsTo maps).1 g.1.injective.injOn).surjOn

omit [Fact p.Prime] in
theorem quadratic_orbit_observable {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : a ∈ Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g '' s)) :
    observable_relation (gram_form_eq_quadratic_of_sum _ ι a) fun ω (l : s) => exists_homogeneous_of_bounded_polynomial ι g l ω := fun ω ω' e => by
  rw [sum_assignment_terms, sum_assignment_terms]
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  exact congrFun e ⟨l, hl⟩

theorem siegel_uniformization_linear_combination {R : Type} [CommRing R] [Fintype R] {E : σ → characteristic_locus → R} (hE : siegel_uniformization_1 fun ω α => E α ω)
    {M : Matrix σ σ R} (hM : IsUnit M) : siegel_uniformization_1 fun ω α => polynomial_expression_bound_map_of_monomials (M α) E ω :=
  hE.comp (prime_condition_of_surjective M.mulVecLin.toAddMonoidHom (Matrix.mulVec_surjective_iff_isUnit.2 hM))
theorem uniformization_pair_of_ne {R : Type} [AddCommGroup R] [Fintype R] {E : σ → characteristic_locus → R} (hE : siegel_uniformization_1 fun ω α => E α ω) {a b : σ}
    (hab : a ≠ b) : siegel_uniformization_1 (exi_114 (E a) (E b)) :=
  hE.comp (prime_condition_of_surjective ((Pi.evalAddMonoidHom _ a).prod (Pi.evalAddMonoidHom _ b)) fun c =>
    ⟨fun α => if α = a then c.1 else c.2, by simp [hab.symm]⟩)

structure ControlledMovingFrame (x : ReductionCompatible W (j + 1)) (m : ℝ) : Prop where
  equivariant_filtration_assignment_of_approx : EquivariantFiltrationAssignment x
  flat : Le x x
  indicator_transform_le_smul : Le x (witt_lift_matrix_condition W)
  unit : ∀ (β : (ZMod (p ^ (j + 1)))ˣ) E, siegel_uniformization_1 E → x (fun ω => β * E ω) = x E
  mass : ∀ E, siegel_uniformization_1 E → matrix_family_bilinear_form (witt_lift_matrix_condition W E) (x E) = m
def V (ι : ℕ ↪ ℕ) (x : ReductionCompatible W (j + 1)) (g : fib_100 p j) (s : Finset ℕ) : W.M.F := prime_power_fiber_scaling_finset_sum s fun l => x (exists_homogeneous_of_bounded_polynomial ι g l)

variable {x y : ReductionCompatible W (j + 1)} {m : ℝ}
theorem smul_orbit_eq_mul (hx : Eqv x) (g' : fib_100 p j) : lie_representation_of_adjoint_generation _ ι g' • V ι x g s = V ι x (g' * g) s := by
  rw [V, smul_finset_sum_character_1]
  exact finset_sum_character_congr_1 fun l _ => by rw [hx _ _ (uniformization_of_reindexed_orbit ι g l), orbit_matrix_mul]
theorem depends_on_prime_indices (hx : Eqv x) (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : supported_on_variables (prime_measure_indices (p ^ (j + 1)) ι d) (V ι x g (Finset.range d)) :=
  (supported_box_cone_and_closed _).1.prime_power_fiber_scaling_finset_sum fun l hl =>
    (hx.exists_base_coordinates_of_galois_stable_line (uniformization_of_reindexed_orbit ι g l)).supported_on_of_depends_on (depends_on_of_support_subset_range ι (hg.2 l (Finset.mem_range.1 hl)))

variable [W.IsDense]
theorem lift_condition_of_prime_power_window {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j} (hG : Num_100 D η l j G) :
    ControlledMovingFrame (G.up (j + 1)) (j * det_scaled_evaluations_eq_smul η) :=
  let ⟨a, b, c, d, e, _⟩ := hG.lifted_filtration_properties h j.le_succ
  ⟨a, b, c, d, e⟩

theorem exists_finite_measure_representation (hx : EquivariantFiltrationAssignment x) {E : σ → characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧ (∀ α, x (E α) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, mem_polar_cone_1 y :=
  let ⟨one, ind⟩ := joint_iff_marginals_and_independence.1 hE
  exists_pairing_cone_subset_polar ind fun α => ⟨hx.preserved_under_nonneg_shift _ (one α), hx.eqv.exists_base_coordinates_of_galois_stable_line (one α)⟩

theorem sum_character_generators_eq (hx : ControlledMovingFrame x m) {E : σ → characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x (polynomial_expression_bound_map_of_monomials (M α) E)) = prime_power_fiber_scaling_finset_sum Finset.univ fun α => x (E α) := by
  let P : Matrix σ σ (ZMod (p ^ (j + 1))) → Prop := fun M =>
    IsUnit M ∧ (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x (polynomial_expression_bound_map_of_monomials (M α) E)) = prime_power_fiber_scaling_finset_sum Finset.univ fun α => x (E α)
  have add : ∀ (n : ℕ) M a b, a ≠ b → P M → P (M.updateRow a (M a + (n : ZMod (p ^ (j + 1))) • M b)) := by
    rintro n M a b hab ⟨unit, e⟩
    have unit' : IsUnit (M.updateRow a (M a + (n : ZMod (p ^ (j + 1))) • M b)) := by
      rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_add_smul_self _ hab, ← Matrix.isUnit_iff_isUnit_det]
    obtain ⟨𝒦, flat, mem, -⟩ := exists_finite_measure_representation hx.equivariant_filtration_assignment_of_approx (siegel_uniformization_linear_combination hE unit)
    obtain ⟨h_arg_13369, h_arg_9020, mem', -⟩ := exists_finite_measure_representation hx.equivariant_filtration_assignment_of_approx (siegel_uniformization_linear_combination hE unit')
    have row : polynomial_expression_bound_map_of_monomials (M a + (n : ZMod (p ^ (j + 1))) • M b) E = fun ω => polynomial_expression_bound_map_of_monomials (M a) E ω + n • polynomial_expression_bound_map_of_monomials (M b) E ω := by
      funext ω
      simp [polynomial_expression_bound_map_of_monomials, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    refine ⟨unit', Eq.trans ?_ e⟩
    rw [flat.sum_eq_pair_add_sum_erase hab mem, h_arg_9020.sum_eq_pair_add_sum_erase hab mem', Matrix.updateRow_self, Matrix.updateRow_ne hab.symm, row,
      hx.flat.local_data_add_nsmul hx.equivariant_filtration_assignment_of_approx.eqv hx.equivariant_filtration_assignment_of_approx.eqv n (uniformization_pair_of_ne (siegel_uniformization_linear_combination hE unit) hab)]
    refine congrArg _ (finset_sum_character_congr_1 fun c hc => ?_)
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc))]
  refine (modular_row_induction ∅ P ⟨isUnit_one, finset_sum_character_congr_1 fun a _ => congrArg x (funext fun ω => ?_)⟩ ?_
    (fun M a b hab _ h => by simpa using add 1 M a b hab h) (add p) M hM (by simp)).2
  · simp [polynomial_expression_bound_map_of_monomials, Matrix.one_apply]
  · rintro M a β ⟨unit, e⟩
    refine ⟨?_, Eq.trans (finset_sum_character_congr_1 fun c _ => ?_) e⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      exact β.isUnit.mul ((Matrix.isUnit_iff_isUnit_det M).1 unit)
    · rcases eq_or_ne c a with rfl | hc
      · rw [Matrix.updateRow_self, ← hx.unit β _ ((joint_iff_marginals_and_independence.1 (siegel_uniformization_linear_combination hE unit)).1 c)]
        exact congrArg x (funext fun ω => by simp [polynomial_expression_bound_map_of_monomials, Finset.mul_sum, mul_assoc])
      · rw [Matrix.updateRow_ne hc]

theorem exists_polar_cone_witness (hx : EquivariantFiltrationAssignment x) (ι : ℕ ↪ ℕ) (g : fib_100 p j) (s : Finset ℕ) :
    ∃ 𝒦 : Set W.M.F, AdditivePairingCone 𝒦 ∧ (∀ l ∈ s, x (exists_homogeneous_of_bounded_polynomial ι g l) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, mem_polar_cone_1 y :=
  (exists_finite_measure_representation hx (uniformization_orbit_matrix ι g s)).imp fun _ h => ⟨h.1, fun l hl => h.2.1 ⟨l, hl⟩, h.2.2⟩

theorem span_eq_implies_subspace_eq (hx : ControlledMovingFrame x m)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have : Fact (1 < p ^ (j + 1)) := ⟨effective_bound_of_prime_power_window p j⟩
  obtain ⟨i, M, hM, row⟩ := projective_matrix_descent e
  obtain ⟨𝒦, flat, mem, -⟩ := exists_polar_cone_witness hx.equivariant_filtration_assignment_of_approx ι g s
  obtain ⟨h_arg_13369, h_arg_9020, mem', -⟩ := exists_polar_cone_witness hx.equivariant_filtration_assignment_of_approx ι g' s'
  have left : V ι x g s = prime_power_fiber_scaling_finset_sum Finset.univ fun α : s => x (exists_homogeneous_of_bounded_polynomial ι g α) :=
    flat.sum_character_congr mem (fun α _ => mem α α.2) fun z _ => (Finset.sum_coe_sort s fun l => matrix_family_bilinear_form z (x (exists_homogeneous_of_bounded_polynomial ι g l))).symm
  have right : V ι x g' s' = prime_power_fiber_scaling_finset_sum Finset.univ fun α : s => x (exists_homogeneous_of_bounded_polynomial ι g' (i α)) :=
    h_arg_9020.sum_character_congr mem' (fun α _ => mem' _ (i α).2) fun z _ =>
      (Finset.sum_coe_sort s' fun l => matrix_family_bilinear_form z (x (exists_homogeneous_of_bounded_polynomial ι g' l))).symm.trans
        (i.sum_comp fun α => matrix_family_bilinear_form z (x (exists_homogeneous_of_bounded_polynomial ι g' α))).symm
  rw [left, right, ← sum_character_generators_eq hx (uniformization_orbit_matrix ι g s) hM]
  refine finset_sum_character_congr_1 fun α _ => congrArg x (funext fun ω => ?_)
  rw [exists_homogeneous_of_bounded_polynomial, exists_fraction_of_adjoin_eq, row, sum_assignment_terms, map_sum]
  simp only [_root_.map_smul, smul_eq_mul]
  rfl
theorem generated_space_eq (hx : ControlledMovingFrame x m) (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) : V ι x 1 (Finset.range d) = V ι x g (Finset.range d) :=
  span_eq_implies_subspace_eq hx (generated_orbit_image_bound hg).symm

theorem filtration_mem_polar (hx : EquivariantFiltrationAssignment x) : mem_polar_cone_1 (V ι x g s) :=
  let ⟨_, flat, mem, preserved_under_nonneg_shift⟩ := exists_polar_cone_witness hx ι g s
  preserved_under_nonneg_shift _ (flat.finset_sum_mem_cone mem)
theorem mem_reindexed_fiber (hx : Eqv x) : V ι x g s ∈ reindexed_fiber_set W ι g :=
  box_cone_of_prime_family.prime_power_fiber_scaling_finset_sum fun l _ => mem_reindexed_fiber_of_bounded (hx.exists_base_coordinates_of_galois_stable_line (uniformization_of_reindexed_orbit ι g l))

theorem subspace_pairing_eq_orbit_pairing (hx : EquivariantFiltrationAssignment x) {i : ℕ} (hi : i ∈ s) {u : W.M.F} (hu : bou_100 (exists_homogeneous_of_bounded_polynomial ι g i) u) :
    matrix_family_bilinear_form (V ι x g s) u = matrix_family_bilinear_form (x (exists_homogeneous_of_bounded_polynomial ι g i)) u := by
  obtain ⟨𝒦, flat, mem, -⟩ := exists_polar_cone_witness hx ι g s
  have split : V ι x g s = V ι x g (s.erase i) ⊞₂ x (exists_homogeneous_of_bounded_polynomial ι g i) := by
    rw [binary_sum_comm, V, V, ← uniformized_polar_family_bound (u := fun l => x (exists_homogeneous_of_bounded_polynomial ι g l)) flat (Finset.notMem_erase i s)
      (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]
  have ind : Indep (fun ω (l : s.erase i) => exists_homogeneous_of_bounded_polynomial ι g l ω) (exists_homogeneous_of_bounded_polynomial ι g i) :=
    (orbit_matrix_reindex ι g (Finset.disjoint_singleton_right.2 (Finset.notMem_erase i s))).mono (fun _ _ e => e)
      fun _ _ e => congrFun e ⟨i, Finset.mem_singleton_self i⟩
  have fix : bou_100 (fun ω (l : s.erase i) => exists_homogeneous_of_bounded_polynomial ι g l ω) (V ι x g (s.erase i)) :=
    (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun l hl => (hx.eqv.exists_base_coordinates_of_galois_stable_line (uniformization_of_reindexed_orbit ι g l)).mono fun _ _ e => congrFun e ⟨l, hl⟩
  have := (polar_cone_of_indep ind (x' := 0) (filtration_mem_polar hx) (fun _ _ => (bilinear_form_zero_left _).le) (by simpa using filtration_mem_polar hx) fix
    (box_cone_and_is_closed_of_bounded_parameters _).1.zero (hx.eqv.exists_base_coordinates_of_galois_stable_line (uniformization_of_reindexed_orbit ι g i)) hu).2.1
  rw [split, ← zero_box_add_1 u, this, bilinear_form_zero_right, zero_add, zero_box_add_1]

theorem weighted_pairing_eq_total_mul (hx : ControlledMovingFrame x m) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ s) :
    matrix_family_bilinear_form (V ι x g s) (reindexed_weighted_element W ι g β) = (β.sum fun _ b => b) * m := by
  rw [(prime_power_scaling_reindex ι g β).independent_sum_matrix_estimate _ (mem_reindexed_fiber hx.equivariant_filtration_assignment_of_approx.eqv), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun l hl => ?_
  rw [(reindexed_orbit_condition ι g l).top, subspace_pairing_eq_orbit_pairing hx.equivariant_filtration_assignment_of_approx (hβ hl) (bounded_parameter_set_of_loc (uniformization_of_reindexed_orbit ι g l).1), matrix_family_pairing_comm,
    hx.mass _ (uniformization_of_reindexed_orbit ι g l)]

theorem reindexed_weighted_sum_single : reindexed_weighted_element W ι g (∑ l ∈ s, Finsupp.single l 1) = V ι (witt_lift_matrix_condition W) g s := by
  refine (prime_power_scaling_reindex ι g _).plane_interpolation_bound (PrimePowerFiberScaling.prime_power_fiber_scaling_finset_sum box_cone_of_prime_family fun l _ => ?_) fun z _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm
  have := prime_power_scaling_reindex (W := W) ι g (Finsupp.single l (1 : ℝ≥0))
  rwa [valuation_matrix_smul_2, one_smul] at this

theorem sum_character_add_reindex (hx : EquivariantFiltrationAssignment x) (hy : EquivariantFiltrationAssignment y) {A B : ℕ → characteristic_locus → ZMod (p ^ (j + 1))}
    (h : siegel_uniformization_1 (exi_114 (fun ω (l : s) => A l ω) fun ω (l : s) => B l ω)) :
    (prime_power_fiber_scaling_finset_sum s fun l => x (A l)) ⊞₂ (prime_power_fiber_scaling_finset_sum s fun l => y (B l)) = prime_power_fiber_scaling_finset_sum s fun l => x (A l) ⊞₂ y (B l) := by
  have sum : siegel_uniformization_1 fun ω (α : s ⊕ s) => Sum.elim (fun l : s => A l) (fun l : s => B l) α ω := by
    convert h.comp (uniform_fibers_of_equiv (Equiv.sumArrowEquivProdArrow s s _).symm) using 1
    funext ω α
    cases α <;> rfl
  obtain ⟨one, ind⟩ := joint_iff_marginals_and_independence.1 sum
  obtain ⟨𝒦, flat, mem, -⟩ := exists_pairing_cone_subset_polar ind (x := Sum.elim (fun l : s => x (A l)) fun l : s => y (B l)) (by
    rintro (l | l)
    exacts [⟨hx.preserved_under_nonneg_shift _ (one (.inl l)), hx.eqv.exists_base_coordinates_of_galois_stable_line (one (.inl l))⟩, ⟨hy.preserved_under_nonneg_shift _ (one (.inr l)), hy.eqv.exists_base_coordinates_of_galois_stable_line (one (.inr l))⟩])
  exact (flat.pair_finset_sum (fun l hl => mem (.inl ⟨l, hl⟩)) fun l hl => mem (.inr ⟨l, hl⟩)).symm

theorem moving_frame_sum_eq (hx : ControlledMovingFrame x m) {τ : residue_coordinate_space} (hτ : is_admissible_residue_configuration (p ^ (j + 1)) (Finset.range d) τ) :
    τ • V even_embedding x 1 (Finset.range d) ⊞₂ witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) =
      V scale_embedding x 1 (Finset.range d) ⊞₂ witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (j + 1)) even_embedding d)) := by
  have one : finitary_linear_group.GeneratedFunctionAlgebra (1 : fib_100 p j) d := ⟨fun _ _ => rfl, fun l hl =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hl))⟩
  have co : ∀ ι l, exists_homogeneous_of_bounded_polynomial ι (1 : fib_100 p j) l = exists_geometric_bound_of_generators _ (ι l) := gram_single_eq
  have h_loc_12377 := finite_group_coordinate_comparison (scaled_embedding_family_bound (effective_bound_of_prime_power_window p j) (Finset.range d))
  have exists_full_root_presentation : τ • V even_embedding x 1 (Finset.range d) =
      prime_power_fiber_scaling_finset_sum (Finset.range d) fun l => x fun ω => exists_geometric_bound_of_generators _ (scale_embedding l) ω + exists_geometric_bound_of_generators _ (even_embedding l) ω := by
    rw [V, smul_finset_sum_character_1]
    refine finset_sum_character_congr_1 fun l hl => ?_
    rw [hx.equivariant_filtration_assignment_of_approx.eqv _ _ (uniformization_of_reindexed_orbit even_embedding 1 l), co, (hτ.2 l hl).1]
    simp only [add_comm]
  rw [exists_full_root_presentation, ← (sum_single_eq_coordinate one).1, reindexed_weighted_sum_single, V, V]
  simp only [co]
  rw [sum_character_add_reindex (A := fun l => exists_geometric_bound_of_generators _ (scale_embedding l)) hx.equivariant_filtration_assignment_of_approx equivariant_valuation_assignment h_loc_12377,
    sum_character_add_reindex (A := fun l ω => exists_geometric_bound_of_generators _ (scale_embedding l) ω + exists_geometric_bound_of_generators _ (even_embedding l) ω) hx.equivariant_filtration_assignment_of_approx equivariant_valuation_assignment (siegel_uniformization_unit_shear h_loc_12377)]
  refine finset_sum_character_congr_1 fun l _ => hx.indicator_transform_le_smul _ _ ?_
  exact uniformization_pair_of_ne (uniformization_row_sum (effective_bound_of_prime_power_window p j) ⟨![scale_embedding l, even_embedding l], by simp [Function.Injective, Fin.forall_fin_two,
    even_embedding_ne_scale_embedding, (even_embedding_ne_scale_embedding l l).symm]⟩) (zero_ne_one' (Fin 2))

end Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
