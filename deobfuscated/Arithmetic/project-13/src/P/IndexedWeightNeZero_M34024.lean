import P.ReindexMul_M78471

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace signed_level_prime_congruence_condition_1

theorem weighted_matrix_condition_finset_sum {K : Type} [Field K] {M : Fin_101.{0} K} (N : Sig_100 M) {σ : Type} (s : Finset σ)
    (u : σ → M.F)
    (hu : ∀ α ∈ s, N.weighted_witt_matrix_condition (u α)) : N.weighted_witt_matrix_condition (PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.weighted_witt_matrix_condition (u α)) → N.weighted_witt_matrix_condition ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.adj_100.weighted_matrix_condition_smul_2 N.adj_100.weighted_matrix_condition_self 0
    | cons a l ih =>
      intro hl
      exact N.adj_100.weighted_matrix_condition_add_2 (hl a (List.mem_cons_self ..))
          (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

theorem gluing_equations_apply {p m : ℕ} (a c : ℕ) (i : ℕ) :
    finsupp_integer_weight_compatibility (Finsupp.single a 1) (homogeneous_gluing_base_change (lie_preservation_equations c : weighted_polynomial_submodule_of_lattice_pairs p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_)
      (le_iSup (fun d => homogeneous_gluing_base_change (lie_preservation_equations c : weighted_polynomial_submodule_of_lattice_pairs p m) i ⊓ weighted_bounds_of_coefficients p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Dg : CommonMeasureFamily W} [W.IsDense] (S : DerivationEmbeddingInvariance Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
include ok

private theorem smul_glued_coordinate {m : ℕ} (ι : ℕ ↪ ℕ) (g : PrimeLocalAnalysis.residue_coordinate_space) {a : weighted_polynomial_submodule_of_lattice_pairs p m}
    (ha : matrix_absolute_value_condition_1 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change a i) =
        S.G (recursive_weight_bound U) (m + 1) i (prime_power_lift_condition_reindex g (exists_valuation_comparison_family ι a)) := by
  rw [S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg a i), S.gluing_component_eq_comparison ok.pf ha hi, (S.equivariant_filtration_of_le ok.pf hi).eqv g _ (uniformization_of_residue_condition ha)]

end signed_level_prime_congruence_condition_1

open signed_level_prime_congruence_condition_1 in
theorem prime_congruence_property : signed_level_prime_congruence_condition_1 := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ h_loc_25116 a
  refine weighted_matrix_condition_finset_sum _ _ _ fun k _ => weighted_matrix_condition_finset_sum _ _ _ fun j _ =>
      (signed_level_realization R h g (split_two_indices A l)).adj_100.weighted_matrix_condition_smul_2 ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (recursive_weight_bound U) (m + 1) ((j : ℕ) + 1) (Z k) = Fin_101.map_mem_cone_of_maps_generators _ ((R.hφ.comp (W.ratio_multiplier_eq h)) Unit)
      (R.X.act.adjoint_sub_eq_smul_imaginary_unit g (R.X.ζ (homogeneous_gluing_base_change (lie_preservation_equations (split_two_indices A k)) ((j : ℕ) + 1)))) := by
    rw [← h_loc_25116 k, ← smul_glued_coordinate S ok _ h (local_fraction_spec g _) hj, ← R.val _ (.inl (homogeneous_base_change_fg _ _)),
      R.X.modular_action_equivariance g _ (.inl (homogeneous_base_change_fg _ _)), congruence_map_fixes_base_change]
    rfl
  rw [e]
  refine (PrimeLocalAnalysis.map_weighted_matrix_condition _ _).2 ((PrimeLocalAnalysis.map_weighted_matrix_condition _ _).2 ?_)
  exact R.X.weighted_matrix_condition_of_integer_weight (.inl (homogeneous_base_change_fg _ _)) (gluing_equations_apply _ _ _)

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace prime_congruence_bound

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}

theorem witt_lift_linearized_chart {S : DerivationEmbeddingInvariance D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : MeasuredPrimeFamily S U lam m) (h : configuration_permutation_subgroup)
    (a : ℕ) :
    (signed_level_realization R h 1 a).up = h • S.blo_106 (recursive_weight_bound U) lam (Function.Embedding.refl ℕ)
        (map_aeval_eq_zero_of_ker_le (lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
  have one : induced_element_map (R.X.act.action_measure_preserving 1) (R.X.padic_value_prime_zpow a).up = (R.X.padic_value_prime_zpow a).up :=
      Mri_100.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inl (Submodule.fg_span_singleton _)), ← EquivariantPrimeFamily.padic_value_prime_zpow_up, ← one]
  exact Mri_100.ext (funext fun _ => rfl)

theorem witt_lift_unit_fiber {S : DerivationEmbeddingInvariance D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : MeasuredPrimeFamily S U lam m) (h : configuration_permutation_subgroup)
    (a : ℕ) :
    (signed_level_realization R h 1 a).exi_145 = h • S.blo_106 (recursive_weight_bound U) lam (Function.Embedding.refl ℕ)
        (hyp (1 : fib_100 p m) a) := by
  have one : induced_element_map (R.X.act.action_measure_preserving 1) (R.X.padic_value_prime_zpow a).exi_145 = (R.X.padic_value_prime_zpow a).exi_145 :=
      Mri_100.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inr (hyp_satisfies_condition 1 a)), ← EquivariantPrimeFamily.prime_power_component_eq_zeta, ← one]
  exact Mri_100.ext (funext fun _ => rfl)

theorem theta_weighted_submodule_bound [W.IsDense] (S : DerivationEmbeddingInvariance D) {γ : ℝ → ℝ≥0} (hγ : InseparableResidueComparison p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)
    (m a : ℕ) :
    PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι a} (S.blo_106 γ lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p m))) := by
  rw [S.submodule_constructions_eq_of_fg (Submodule.fg_span_singleton _)]
  refine (S.prime_profile_mem_and_norm_sq hγ (Submodule.fg_span_singleton _)).2.1.supported_on_of_depends_on fun ω ω' e =>
      funext fun v => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  show exists_valuation_comparison_family ι v.1 ω = exists_valuation_comparison_family ι v.1 ω'
  rw [← hc, exists_valuation_comparison_family, PrimeLocalAnalysis.gram_form_smul]
  exact congrArg (c * ·) (depends_on_of_index_mem (Finset.mem_singleton_self _) e)

theorem exists_finite_move_support {X : Type} [MulAction PrimeLocalAnalysis.residue_coordinate_space X] {y : X} {n : prime_measure_index}
    (hy : PrimeLocalAnalysis.supported_on_variables {n} y)
    (σ : Equiv.Perm prime_measure_index) (g : PrimeLocalAnalysis.residue_coordinate_space)
    (hg : ∀ I : Finset prime_measure_index, RelationTerm.move g.1 (exists_integral_tuple_of_valuation_bound I) = exists_integral_tuple_of_valuation_bound (I.image σ) ∧
      RelationTerm.move g.1 (exists_common_exceptional_integer I) = exists_common_exceptional_integer (I.image σ)) :
    PrimeLocalAnalysis.supported_on_variables {σ n} (g • y) := by
  have hB : (PrimeLocalAnalysis.FilteredNilpotentGenerators.mk g {n}).power_series_evaluation_condition (g • y) := by
    show PrimeLocalAnalysis.supported_on_variables {n} (g⁻¹ • g • y)
    rwa [inv_smul_smul]
  have := (PrimeLocalAnalysis.FilteredNilpotentGenerators.relation_congr (B := ⟨g, {n}⟩) (B' := PrimeLocalAnalysis.FilteredNilpotentGenerators.extract_weighted_indices {σ n}) ?_ ?_
      (g • y)).1 hB
  · simpa [PrimeLocalAnalysis.FilteredNilpotentGenerators.power_series_evaluation_condition, PrimeLocalAnalysis.FilteredNilpotentGenerators.extract_weighted_indices] using this
  · show RelationTerm.move g.1 (exists_integral_tuple_of_valuation_bound {n}) = RelationTerm.move (1 : PrimeLocalAnalysis.residue_coordinate_space).1 (exists_integral_tuple_of_valuation_bound {σ n})
    rw [(hg _).1, Finset.image_singleton]
    rfl
  · show RelationTerm.move g.1 (exists_common_exceptional_integer {n}) = RelationTerm.move (1 : PrimeLocalAnalysis.residue_coordinate_space).1 (exists_common_exceptional_integer {σ n})
    rw [(hg _).2, Finset.image_singleton]
    rfl

end prime_congruence_bound

open prime_congruence_bound in
theorem prime_congruence_estimate : prime_congruence_bound := by
  intro cs matrix_map_mul_1 integer_matrix_certificate_spec tm hz _ p _ _ W _ D S U lam m hU hUI ok R A B _ _ _ _ Z Z' int_109 hZ'
  let ι := Function.Embedding.refl ℕ
  let E : ℕ → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ (m + 1)) := fun l => exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)
  obtain ⟨I, hI⟩ := (equivariant_action_of_compatibility m Z).2
  obtain ⟨I', hI'⟩ := (equivariant_action_of_compatibility m Z').2
  set M := (I ∪ I').sup (fun n : prime_measure_index => n.2) + Fintype.card A + 1 with hM
  let F : B → ℕ := fun b => M + Fintype.equivFin B b
  have nonproportional_of_distinct_unit_residues : ∀ b, PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (F b) ∉ I ∪ I' := fun b hb => by
    have := Finset.le_sup (f := fun n : prime_measure_index => n.2) hb
    simp only [PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq, F] at this
    omega
  let t : A ⊕ B → ℕ := Sum.elim (split_two_indices A) F
  have eq_zero_of_image_eq_zero_1 : Function.Injective t := by
    have low : ∀ x, split_two_indices A x ≤ Fintype.card A := fun x => (Fintype.equivFin A x).isLt
    rintro (x | x) (y | y) e
    · exact congrArg Sum.inl ((split_two_indices A).injective e)
    · have := low x
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · have := low y
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · simp only [t, Sum.elim_inr, F] at e
      exact congrArg Sum.inr ((Fintype.equivFin B).injective (Fin.ext (by omega)))
  set c := split_two_indices (A ⊕ B)
  let τ : ℕ → ℕ := fun l => if h : ∃ k, c k = l then t h.choose else l
  have hτ : ∀ k, τ (c k) = t k := fun k => by
    have ex : ∃ k', c k' = c k := ⟨k, rfl⟩
    simp only [τ, ex, ↓reduceDIte]
    exact congrArg t (c.injective ex.choose_spec)
  let f : prime_measure_index → prime_measure_index := fun n => (n.1, τ n.2)
  let I₀ : Finset prime_measure_index := Finset.univ.image fun k => PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (c k)
  have inj : Set.InjOn f I₀ := by
    intro n₁ h₁ n₂ h₂ e
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.1 h₂
    have : t k₁ = t k₂ := by
      rw [← hτ, ← hτ]
      exact congrArg Prod.snd e
    rw [eq_zero_of_image_eq_zero_1 this]
  obtain ⟨σ, S₀, keep, h_loc_25158, fix⟩ := FiniteCounting_2.exists_finite_support_extension I₀ f inj fun _ _ => rfl
  have hσ : ∀ k, σ (PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (c k)) = PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (t k) :=
      fun k => by
    rw [h_loc_25158 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    show (_, τ (c k)) = _
    rw [hτ]
    rfl
  obtain ⟨g₀, hg₀, act, mat_109⟩ := move_eq_image_of_perm σ
    (fun n => by show (σ n).1 + 2 = n.1 + 2; rw [keep]) S₀ fix
  let π : PrimeLocalAnalysis.residue_coordinate_space := ⟨g₀, S₀, hg₀⟩
  have hπ : ∀ k, PrimeLocalAnalysis.prime_power_lift_condition_reindex π (E (c k)) = E (t k) := fun k => by
    funext ω
    show exists_valuation_comparison_family ι (lie_preservation_equations (c k)) (g₀.symm ω) = exists_valuation_comparison_family ι (lie_preservation_equations (t k)) ω
    simp only [exists_valuation_comparison_family, lie_preservation_equations, PrimeLocalAnalysis.gram_single_eq]
    show (((g₀.symm ω (PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (c k))) : ℕ) : ZMod (p ^ (m + 1))) =
        ((ω (PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (t k)) : ℕ) : ZMod (p ^ (m + 1)))
    have := act (g₀.symm ω) (PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (c k))
    rw [Equiv.apply_symm_apply, hσ] at this
    rw [this]
  let V : B → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ (m + 1)) := fun b => E (F b)
  have h_loc_6158 : ∀ {J : Finset prime_measure_index} {g : PrimeLocalAnalysis.residue_coordinate_space}, Renaming g.1 J → J ⊆ I ∪ I' →
      ∀ b, PrimeLocalAnalysis.prime_power_lift_condition_reindex g (V b) = V b := fun blo_104 sub b =>
    PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on blo_104 (Finset.disjoint_singleton_right.2 fun h => nonproportional_of_distinct_unit_residues b (sub h))
      (depends_on_of_index_mem (Finset.mem_singleton_self _))
  have carry : ∀ (Y : A → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ (m + 1))), PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => Y α ω) →
      (∀ b, PrimeLocalAnalysis.prime_power_lift_condition_reindex (equivariant_action_of_compatibility m Y) (V b) = V b) →
      ∀ k, PrimeLocalAnalysis.prime_power_lift_condition_reindex (equivariant_action_of_compatibility m Y * π) (E (c k)) = Sum.elim Y V k := by
    intro Y hY hc k
    show PrimeLocalAnalysis.prime_power_lift_condition_reindex (equivariant_action_of_compatibility m Y) (PrimeLocalAnalysis.prime_power_lift_condition_reindex π (E (c k))) = _
    rw [hπ]
    cases k with
    | inl x => exact cs p m Y hY x
    | inr b => exact hc b
  have eventually_norm_sub_fderiv_le_second_variable : ∀ (Y : A → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ (m + 1))), PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => Y α ω) →
      (∀ b, PrimeLocalAnalysis.prime_power_lift_condition_reindex (equivariant_action_of_compatibility m Y) (V b) = V b) →
          PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => Sum.elim Y V α ω) := by
    intro Y hY hc
    have := (PrimeLocalAnalysis.ResidueLinearAlgebra.siegel_uniformization_torsion_orbit_sum ι (1 : fib_100 p m) c).prime_power_lift_condition_reindex (equivariant_action_of_compatibility m Y * π)
    convert this using 1
    funext ω α
    exact (congrFun (carry Y hY hc α) ω).symm
  have level : ∀ (Y : A → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ (m + 1)))
      (hY : PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => Y α ω))
      (hc : ∀ b, PrimeLocalAnalysis.prime_power_lift_condition_reindex (equivariant_action_of_compatibility m Y) (V b) = V b) (b : B),
      level_set_compatibility (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) (theta_residue_matrix R) (Sum.elim Y V) (.inr b)
        (signed_level_realization R (equivariant_action_of_compatibility m Y * π) 1 (c (.inr b))) := fun Y hY hc b =>
    ⟨integer_matrix_certificate_spec p W D S U lam m hU hUI ok R (Sum.elim Y V) (equivariant_action_of_compatibility m Y * π) 1 (.inr b) (eventually_norm_sub_fderiv_le_second_variable Y hY hc) rfl
             (one_action_eq _)
             (carry Y hY hc),
      tm cs matrix_map_mul_1 p W D S U lam m hU hUI ok R (Sum.elim Y V) (equivariant_action_of_compatibility m Y * π) 1 (.inr b)
          (eventually_norm_sub_fderiv_le_second_variable Y hY hc) rfl (one_action_eq _)
        (carry Y hY hc)⟩
  have hV := h_loc_6158 hI Finset.subset_union_left
  have hV' := h_loc_6158 hI' Finset.subset_union_right
  refine ⟨V, eventually_norm_sub_fderiv_le_second_variable Z int_109 hV, eventually_norm_sub_fderiv_le_second_variable Z' hZ' hV', fun b => ⟨_, level Z int_109 hV b, ?_⟩⟩
  convert level Z' hZ' hV' b using 1
  have move : ∀ {J : Finset prime_measure_index} {g : PrimeLocalAnalysis.residue_coordinate_space}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ {y : W.M.F},
      PrimeLocalAnalysis.supported_on_variables {PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (c (.inr b))} y → (g * π) • y = π • y := by
    intro J g blo_104 sub y hy
    rw [mul_smul]
    refine exists_finite_move_support hy σ π mat_109 g J blo_104
        (Finset.disjoint_singleton_left.2 fun h => nonproportional_of_distinct_unit_residues b (sub ?_))
    rw [hσ] at h
    exact h
  have up := theta_weighted_submodule_bound S ok.pf lam ι m (c (.inr b))
  have exi_145 := (hz p W D S U lam m ι (c (.inr b)) hU hUI ok).2
  refine Sig_100.ext ?_ ?_
  · rw [witt_lift_linearized_chart, witt_lift_linearized_chart, move hI Finset.subset_union_left up,
        move hI' Finset.subset_union_right up]
  · rw [witt_lift_unit_fiber, witt_lift_unit_fiber, move hI Finset.subset_union_left exi_145,
        move hI' Finset.subset_union_right exi_145]

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace signed_level_prime_congruence_condition

variable {p m : ℕ}

theorem valuation_comparison_sum_smul (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1)))
    (u : A → weighted_polynomial_submodule_of_lattice_pairs p m) :
    exists_valuation_comparison_family ι (∑ k, c k • u k) = fun ω => ∑ k, c k * exists_valuation_comparison_family ι (u k) ω := by
  funext ω
  let L : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
    { toFun := fun a => exists_valuation_comparison_family ι a ω
      map_add' := fun a b => congrFun (PrimeLocalAnalysis.form_add_period ι a b) ω
      map_smul' := fun r a => congrFun (PrimeLocalAnalysis.gram_form_smul ι r a) ω }
  change L (∑ k, c k • u k) = ∑ k, c k * L (u k)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

theorem indexed_weight_ne_zero {A : Type} [Fintype A] (k : A) : split_two_indices A k ≠ 0 := by
  simp [split_two_indices]

theorem sum_smul_basis_apply {A : Type} [Fintype A] (j : A ↪ ℕ) (c : A → ZMod (p ^ (m + 1))) (k : A) :
    (∑ k', c k' • lie_preservation_equations (j k') : weighted_polynomial_submodule_of_lattice_pairs p m) (j k) = c k := by
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, lie_preservation_equations, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right fun e => hb (j.injective e))
    (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left rfl]

theorem split_lie_equations_zero {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) :
    (∑ k, c k • lie_preservation_equations (split_two_indices A k) : weighted_polynomial_submodule_of_lattice_pairs p m) 0 = 0 := by
  simp [Finsupp.finsetSum_apply, fun k => (indexed_weight_ne_zero k).symm]

theorem update_basis_of_ne {a b : ℕ} (u : weighted_polynomial_submodule_of_lattice_pairs p m) (h : b ≠ a) : (update_index_pair a u).1 (lie_preservation_equations b) = lie_preservation_equations b := by
  rw [transvection_apply_1]
  simp [h]

theorem update_basis_self {a : ℕ} {u : weighted_polynomial_submodule_of_lattice_pairs p m} (h : u a = 1) : (update_index_pair a u).1 (lie_preservation_equations a) = u := by
  rw [transvection_apply_1]
  conv_rhs => rw [← Finsupp.single_add_erase a u, h]
  simp

theorem update_fixes_hyperplane_1 (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) : aeval_preserves_congruence (update_index_pair a u) (hyp 1 a) = hyp 1 a := by
  ext w
  simp only [aeval_preserves_congruence, Submodule.mem_map, mem_hyp_one_iff_1]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((update_index_pair a u).1 x) a = 0
    rw [transvection_apply_1]
    simp [hx]
  · intro hw
    exact ⟨w, hw, by change (update_index_pair a u).1 w = w; rw [transvection_apply_1, hw, zero_smul, add_zero]⟩

theorem update_fixes_zero_hyperplane {a : ℕ} {u : weighted_polynomial_submodule_of_lattice_pairs p m} (ha : a ≠ 0) (hu : u 0 = 0) :
    aeval_preserves_congruence (update_index_pair a u) (hyp 1 0) = hyp 1 0 := by
  ext w
  simp only [aeval_preserves_congruence, Submodule.mem_map, mem_hyp_one_iff_1]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((update_index_pair a u).1 x) 0 = 0
    rw [transvection_apply_1]
    simp [hx, hu, Finsupp.erase_ne (Ne.symm ha)]
  · intro hw
    refine ⟨(update_index_pair a (-u)).1 w, ?_, ?_⟩
    · rw [transvection_apply_1]
      simp [hw, hu, Finsupp.erase_ne (Ne.symm ha)]
    · change (update_index_pair a u).1 ((update_index_pair a (-u)).1 w) = w
      rw [transvection_apply_1, transvection_apply_1]
      simp

variable [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

theorem linearized_chart_eq_diagonal (S : DerivationEmbeddingInvariance D) {γ : ℝ → ℝ≥0} (hγ : InseparableResidueComparison p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {u : weighted_polynomial_submodule_of_lattice_pairs p m}
    (hu : matrix_absolute_value_condition_1 u) :
    S.blo_106 γ lam ι (map_aeval_eq_zero_of_ker_le u) = S.G γ (m + 1) (m + 1) (exists_valuation_comparison_family ι u) := by
  rw [show map_aeval_eq_zero_of_ker_le u = homogeneous_gluing_base_change u (m + 1) from (gluing_at_succ u).symm, S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg _ _), S.gluing_component_eq_comparison hγ hu le_rfl]

end signed_level_prime_congruence_condition

open signed_level_prime_congruence_condition in
theorem congruence_at_prime : signed_level_prime_congruence_condition := by
  intro prime_power_criterion move the_104 h_arg_7339 hz _ p _ _ W _ D S U lam m hU hI ok R ι A _ _ i l c hc
  set v : weighted_polynomial_submodule_of_lattice_pairs p m := ∑ k, c k • lie_preservation_equations (i k) with h_loc_15804
  set v' : weighted_polynomial_submodule_of_lattice_pairs p m := ∑ k, c k • lie_preservation_equations (split_two_indices A k) with h_arg_3224
  have wed_100 : v (i l) = 1 := by rw [h_loc_15804, sum_smul_basis_apply, hc]
  have hv' : v' (split_two_indices A l) = 1 := by rw [h_arg_3224, sum_smul_basis_apply, hc]
  have extend_apply : ∀ k, Function.extend (split_two_indices A) (fun k => ι (i k)) id (split_two_indices A k) =
      ι (i k) :=
    fun k => (split_two_indices A).injective.extend_apply _ _ k
  have inj : Set.InjOn (fun n : prime_measure_index => (n.1, Function.extend (split_two_indices A) (fun k => ι (i k)) id n.2))
      ↑(Finset.univ.image fun k => PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (split_two_indices A k)) := by
    intro n hn n' hn' e
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hn hn'
    obtain ⟨k, rfl⟩ := hn
    obtain ⟨k', rfl⟩ := hn'
    have e2 := congrArg Prod.snd e
    simp only [PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq, extend_apply] at e2
    rw [i.injective (ι.injective e2)]
  obtain ⟨σ, T, hσ1, h_loc_2414, h_loc_23734⟩ := FiniteCounting_2.exists_finite_support_extension _ _ inj fun _ _ => rfl
  have h_loc_20629 : ∀ k, σ (PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (split_two_indices A k)) =
      PrimeLocalAnalysis.sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (ι (i k)) := fun k => by
    rw [h_loc_2414 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    exact Prod.ext rfl (extend_apply k)
  obtain ⟨h₀, h_loc_25116, happ, homogeneous_component_mem_move⟩ := move_eq_image_of_perm σ
    (fun n => show (σ n).1 + 2 = n.1 + 2 by rw [hσ1]) T h_loc_23734
  let h : PrimeLocalAnalysis.residue_coordinate_space := ⟨h₀, ⟨T, h_loc_25116⟩⟩
  have h_loc_8305 : ∀ k, PrimeLocalAnalysis.prime_power_lift_condition_reindex h (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (lie_preservation_equations (split_two_indices A k) : weighted_polynomial_submodule_of_lattice_pairs p m)) =
      exists_valuation_comparison_family ι (lie_preservation_equations (i k)) := by
    intro k
    funext ω
    simp only [exists_valuation_comparison_family, lie_preservation_equations, PrimeLocalAnalysis.gram_single_eq, PrimeLocalAnalysis.prime_power_lift_condition_reindex, Function.comp_apply, PrimeLocalAnalysis.exists_geometric_bound_of_generators,
      Function.Embedding.refl_apply]
    rw [← h_loc_20629 k, ← happ (h₀.symm ω)]
    simp
  have complex_function_pairing : PrimeLocalAnalysis.prime_power_lift_condition_reindex h (exists_valuation_comparison_family (Function.Embedding.refl ℕ) v') = exists_valuation_comparison_family ι v := by
    rw [h_arg_3224, h_loc_15804, valuation_comparison_sum_smul, valuation_comparison_sum_smul]
    funext ω
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← h_loc_8305 k]
    rfl
  set g : fib_100 p m := update_index_pair (split_two_indices A l) v'
  have hg0 : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 := update_basis_of_ne v' (indexed_weight_ne_zero l).symm
  have hg1 : aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 :=
      update_fixes_zero_hyperplane (indexed_weight_ne_zero l) (by rw [h_arg_3224]; exact split_lie_equations_zero c)
  have int_109 : ∀ k, PrimeLocalAnalysis.prime_power_lift_condition_reindex h (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (g.1 (lie_preservation_equations (split_two_indices A k)))) =
      Function.update (fun k => exists_valuation_comparison_family ι (lie_preservation_equations (i k) : weighted_polynomial_submodule_of_lattice_pairs p m)) l (exists_valuation_comparison_family ι v) k := by
    intro k
    by_cases hk : k = l
    · subst hk
      rw [update_basis_self hv', Function.update_self, complex_function_pairing]
    · rw [update_basis_of_ne v' ((split_two_indices A).injective.ne hk), Function.update_of_ne hk, h_loc_8305 k]
  have h_loc_8499 : PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => Function.update (fun k => exists_valuation_comparison_family ι (lie_preservation_equations (i k) : weighted_polynomial_submodule_of_lattice_pairs p m)) l
      (exists_valuation_comparison_family ι v) α ω) := by
    have := (PrimeLocalAnalysis.ResidueLinearAlgebra.siegel_uniformization_torsion_orbit_sum (Function.Embedding.refl ℕ) g (split_two_indices A)).prime_power_lift_condition_reindex h
    convert this using 1
    funext ω α
    rw [← int_109 α]
    rfl
  refine ⟨signed_level_realization R h g (split_two_indices A l), ⟨the_104 p W D S U lam m hU hI ok R _ h g l h_loc_8499 hg0 hg1 int_109,
    h_arg_7339 prime_power_criterion move p W D S U lam m hU hI ok R _ h g l h_loc_8499 hg0 hg1 int_109⟩, ?_, ?_⟩
  · change h • induced_element_map R.hφ (R.X.a g • (R.X.padic_value_prime_zpow (split_two_indices A l)).up) = _
    rw [EquivariantPrimeFamily.padic_value_prime_zpow_up, R.X.smul_zeta_eq g (.inl (Submodule.fg_span_singleton _)), map_aeval_eq_zero_of_ker_le, map_span_eq_span_image,
        Set.image_singleton,
      update_basis_self hv', R.val _ (.inl (Submodule.fg_span_singleton _)),
          linearized_chart_eq_diagonal S ok.pf lam _ (primitive_of_coordinate_one hv'),
      linearized_chart_eq_diagonal S ok.pf lam _ (primitive_of_coordinate_one wed_100),
          (S.equivariant_filtration_of_le ok.pf le_rfl).eqv h _ (uniformization_of_residue_condition (primitive_of_coordinate_one hv')), complex_function_pairing]
  · change h • induced_element_map R.hφ (R.X.a g • (R.X.padic_value_prime_zpow (split_two_indices A l)).exi_145) = _
    have hneg : h • PrimeLocalAnalysis.finite_coordinate_element W {signed_matrix_term p m (Function.Embedding.refl ℕ) (split_two_indices A l)} =
        PrimeLocalAnalysis.finite_coordinate_element W {signed_matrix_term p m ι (i l)} := by
      have e := PrimeLocalAnalysis.FilteredNilpotentGenerators.counterexample_condition_congr (W := W)
          (B := ⟨h, {signed_matrix_term p m (Function.Embedding.refl ℕ) (split_two_indices A l)}⟩)
        (B' := PrimeLocalAnalysis.FilteredNilpotentGenerators.extract_weighted_indices {signed_matrix_term p m ι (i l)}) (by
          show RelationTerm.move h₀ (exists_common_exceptional_integer _) = RelationTerm.move (1 : Equiv.Perm characteristic_locus) (exists_common_exceptional_integer _)
          rw [(homogeneous_component_mem_move _).2, Finset.image_singleton, RelationTerm.move_one]
          exact congrArg (fun n => exists_common_exceptional_integer ({n} : Finset prime_measure_index)) (h_loc_20629 l))
      simpa [PrimeLocalAnalysis.FilteredNilpotentGenerators.exi_106, PrimeLocalAnalysis.FilteredNilpotentGenerators.extract_weighted_indices] using e
    rw [EquivariantPrimeFamily.prime_power_component_eq_zeta, R.X.smul_zeta_eq g (.inr (hyp_satisfies_condition 1 _)), update_fixes_hyperplane_1,
        R.val _ (.inr (hyp_satisfies_condition 1 _)),
      (hz p W D S U lam m (Function.Embedding.refl ℕ) (split_two_indices A l) hU hI ok).1,
      (hz p W D S U lam m ι (i l) hU hI ok).1, PrimeLocalAnalysis.smul_box_add, smul_comm h lam,
      (S.equivariant_filtration_co ok.pf lam (m + 1)).eqv h _ (uniformization_of_residue_condition weighted_integer_admissible), h_loc_8305 l, hneg]

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end
