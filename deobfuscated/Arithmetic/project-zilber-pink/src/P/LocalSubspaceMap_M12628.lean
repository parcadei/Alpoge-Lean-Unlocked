module
public import P.CompactChartDensityGluing_M21712
public import P.Core_M09732
import P.EvalMemOfSupInfClosed_M08215

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
open int_102.Sub Closed_1 FiniteMatrix_5
universe u

structure PureSubobjectMap (M : Fin_101.{0} ℚ) (T : Closed_1) where
  disjoint_average_norm_dist_bounds : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.PrincipalPartBasis (disjoint_average_norm_dist_bounds S) ∧ T.exi_111 (disjoint_average_norm_dist_bounds S) = Fin_101.eta_100 S
  sum_index_submodule : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    disjoint_average_norm_dist_bounds (S.sum_index_submodule S' : M.Sub (ι ⊕ κ)) = (disjoint_average_norm_dist_bounds S).sum_index_submodule (disjoint_average_norm_dist_bounds S')
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    disjoint_average_norm_dist_bounds (S ⊓ S'.exi_108 (cast_int_matrix ℚ t)) = disjoint_average_norm_dist_bounds S ⊓ (disjoint_average_norm_dist_bounds S').exi_108 t
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (disjoint_average_norm_dist_bounds S).map t ≤ disjoint_average_norm_dist_bounds (S.map (cast_int_matrix ℚ t))

private theorem map_and_bound_smul_invariant {ι κ : Type} [Fintype ι] [Fintype κ] {M : Fin_101.{0} ℚ} {c : ℚ} (hc : IsUnit c)
    (t : Matrix κ ι ℚ) (A : M.Sub ι) (B : M.Sub κ) : A.map (c • t) = A.map t ∧ B.exi_108 (c • t) = B.exi_108 t :=
  ⟨Subtype.ext (by simp [arithmetic_action_smul, Submodule.map_smul, hc.ne_zero]),
    Subtype.ext (by simp [arithmetic_action_smul, Submodule.comap_smul, hc.ne_zero])⟩

theorem normalized_measure_selection (M : Fin_101.{0} ℚ) (hm : M.paired_integrals_eq_diagonal = 1) (T : Closed_1) {A : Type} (U : A → M.Sub Unit)
    (V : A → T.Sub Unit) (gen : ∀ (ι : Type) [Fintype ι], M.SubspaceDivisorData (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.PrincipalPartBasis (V a)) (top : ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.exi_111 (T.exists_nsmul_mem_lattice_span (int_102.Sub.is_unit_of_specialized_block_matrix v fun i => V (a i))) = Fin_101.eta_100 (matrix_subspace v fun i => U (a i))) :
    ∃ b : PureSubobjectMap M T, ∀ a, b.disjoint_average_norm_dist_bounds (U a) = V a := by
  obtain ⟨f, hU, hrk, hinf, is_unit_of_matrix_base_change⟩ := generation_of_principal_parts gen pure (top.imp fun _ h => h.1) rk
  have hi : ∀ {ι : Type} [Fintype ι] (S S' : M.Sub ι), (f ι (S ⊓ S')).1 = (f ι S).1 ⊓ (f ι S').1 :=
    fun S S' => congrArg Subtype.val (hinf _ S S')
  have mono : ∀ {ι : Type} [Fintype ι] {S S' : M.Sub ι}, S ≤ S' → (f ι S).1 ≤ (f ι
      S').1 := fun h => by
    rw [← inf_eq_left.2 h, hi]; exact inf_le_right
  have hs : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      T.exists_nsmul_mem_lattice_span ((f ι S).1.map t) = (f κ (S.map (cast_int_matrix ℚ t))).1 := fun t S => by rw [is_unit_of_matrix_base_change]; rfl
  have hle : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (cast_int_matrix ℚ t))).1 := fun t S => hs t S ▸
    (principal_part_basis_limit (T.matrix_mem_1 t _ (f _ S).2.1) (map_le_pow_of_le_pow t (f _ S).2.2.1)).2.1
  have h_loc_7770 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
      S.map (cast_int_matrix ℚ t) ≤ S' → (f ι S).1 ≤ (f κ S').1.exi_108 t := fun t S S' h =>
    map_le_iff_le_comap_2.1 ((hle t S).trans (mono h))
  refine ⟨⟨⟨fun S => (f _ S).1, fun _ _ h => mono h⟩, fun S => ⟨(f _ S).2, hrk _ S⟩, fun S S' => ?_,
    fun t S S' => ?_, fun t S => ?_⟩, hU⟩
  · have hp := (f _ S).2.sum_index_submodule (f _ S').2
    show (f _ _).1 = ((f _ S).1).sum_index_submodule (f _ S').1
    refine PrincipalPartBasis.eq_of_le_of_coatom (f _ _).2 hp.1 ?_ (by rw [hp.2, hrk, hrk, hrk, Fin_101.measure_sum_index_submodule])
    rw [sum_index_submodule_eq_inf (f _ S).1]
    refine le_inf (h_loc_7770 _ _ _ ?_) (h_loc_7770 _ _ _ ?_) <;> rw [cast_int_selection_matrix, map_le_iff_le_comap_2, sum_index_submodule_eq_inf]
    exacts [inf_le_left, inf_le_right]
  · have hX := (f _ S).2
    have hY := (f _ S').2
    show (f _ _).1 = (f _ S).1 ⊓ ((f _ S').1).exi_108 t
    refine PrincipalPartBasis.eq_of_le_of_coatom (f _ _).2 (hX.subspace_correspondence_inf_matrix t hY) (le_inf (mono inf_le_left) (h_loc_7770 _ _ _
        (map_le_iff_le_comap_2.2 inf_le_right))) ?_
    have e1 := dimension_map_add_kernel (hX.subspace_correspondence_inf_matrix t hY) t
    rw [inf_assoc, ← int_102.Sub.comap_inf_1, inf_bot_eq, map_inf_comap, lattice_span_inf_1 (T.matrix_mem_1 t _ hX.1)
        (map_le_pow_of_le_pow t hX.2.1) hY.1 hY.2.1,
      invariant_iff_forall_mem hY, hs, ← hi, hrk] at e1
    have e2 := dimension_map_add_kernel hX t
    rw [hs, hrk, hrk] at e2
    have m1 := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ t) (S ⊓ S'.exi_108 (cast_int_matrix ℚ t))
    rw [map_inf_comap, inf_assoc, ← int_102.Sub.comap_inf_1, inf_bot_eq] at m1
    have dot_product_singleton_words := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ t) S
    rw [hrk]; linarith
  · exact hle t S

namespace PureSubobjectMap
variable {M : Fin_101.{0} ℚ} {T : Closed_1} (b : PureSubobjectMap M T) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem image_top_eq_power (hm : M.paired_integrals_eq_diagonal = 1) : b.disjoint_average_norm_dist_bounds (⊤ : M.Sub ι) = T.o.pow ι :=
  PrincipalPartBasis.eq_of_le_of_coatom (b.pure ⊤).1 principal_part_basis_pow.1 (b.pure ⊤).1.2.1 (by rw [(b.pure ⊤).2, Fin_101.rank_top_eq_card, hm,
      mul_one, principal_part_basis_pow.2])
theorem local_image_bot : b.disjoint_average_norm_dist_bounds (⊥ : M.Sub ι) = ⊥ :=
  (PrincipalPartBasis.eq_of_le_of_coatom bot_basis_and_rank.1 (b.pure ⊥).1 bot_le (by rw [(b.pure ⊥).2, Fin_101.bottom_weight_eq_zero,
      bot_basis_and_rank.2])).symm
theorem prime_map_inf (S S' : M.Sub ι) : b.disjoint_average_norm_dist_bounds (S ⊓ S') = b.disjoint_average_norm_dist_bounds S ⊓ b.disjoint_average_norm_dist_bounds S' := by
  classical
  simpa [cast_int_matrix_one_1] using b.comap (1 : Matrix ι ι ℤ) S S'
theorem lattice_span_sup (S S' : M.Sub ι) : b.disjoint_average_norm_dist_bounds (S ⊔ S') = T.exists_nsmul_mem_lattice_span (b.disjoint_average_norm_dist_bounds S ⊔ b.disjoint_average_norm_dist_bounds S') := by
  have hX := (b.pure S).1
  have hY := (b.pure S').1
  have hC := (T.C ι).sup_mem hX.1 hY.1
  have e := lattice_span_rank_add hX.1 hX.2.1 hY.1 hY.2.1
  rw [invariant_iff_forall_mem hX, invariant_iff_forall_mem hY, invariant_iff_forall_mem (hX.log_quadratic_bound hY), ← b.prime_map_inf, (b.pure (S ⊓ S')).2, (b.pure S).2,
      (b.pure S').2] at e
  refine (PrincipalPartBasis.eq_of_le_of_coatom (principal_part_basis_limit hC (sup_le hX.2.1 hY.2.1)).1 (b.pure _).1
    (saturation_le_prime hC (b.pure _).1 (sup_le (b.disjoint_average_norm_dist_bounds.mono le_sup_left) (b.disjoint_average_norm_dist_bounds.mono le_sup_right))) ?_).symm
  rw [(b.pure _).2]; linarith [Fin_101.weight_sup_add_weight_inf S S']
theorem principal_basis_estimate (S S' : M.Sub ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (b.disjoint_average_norm_dist_bounds S) (T.exists_group_factorization φ (b.disjoint_average_norm_dist_bounds S')) ≤ ENNReal.ofReal φ * M.rel S S' := by
  have h := (b.pure S).1.principal_basis_estimate (b.pure S').1 hφ
  rw [← b.prime_map_inf, (b.pure S).2, (b.pure (S ⊓ S')).2] at h
  refine h.trans_eq ?_
  rw [Fin_101.rel_eq_of_real, ← ENNReal.ofReal_mul hφ]; rfl
private theorem local_subspace_map (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.disjoint_average_norm_dist_bounds (S.map (cast_int_matrix ℚ t)) = T.exists_nsmul_mem_lattice_span ((b.disjoint_average_norm_dist_bounds S).map t) := by
  have hX := (b.pure S).1
  have hC := T.matrix_mem_1 t _ hX.1
  refine (PrincipalPartBasis.eq_of_le_of_coatom (principal_part_basis_limit hC (map_le_pow_of_le_pow t hX.2.1)).1 (b.pure _).1 (saturation_le_prime hC (b.pure _).1
      (b.map t S)) ?_).symm
  have e := dimension_map_add_kernel hX t
  have k := b.comap t S ⊥
  rw [b.local_image_bot] at k
  rw [← k, (b.pure S).2, (b.pure _).2] at e
  have m := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ t) S
  rw [(b.pure _).2]; linarith

section AdmissibleSubobjectAction
variable {Γ : Type} [Group Γ] (a : int_102.AdmissibleSubobjectAction Γ M.toint_102) (a' : T.AdmissibleSubobjectAction Γ) (g : Γ)
private theorem action_commutes_with_average (hm : M.paired_integrals_eq_diagonal = 1) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, a'.app g (b.disjoint_average_norm_dist_bounds U) = b.disjoint_average_norm_dist_bounds ((a.hom g).app Unit U)) {S : M.Sub ι} (hS : int_102.GeneratedSublattice 𝒰 ι S) :
    a'.app g (b.disjoint_average_norm_dist_bounds S) = b.disjoint_average_norm_dist_bounds ((a.hom g).app ι S) := by
  have h_loc_17304 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
      b.disjoint_average_norm_dist_bounds (X.exi_108 (cast_int_matrix ℚ t)) = T.o.pow ι ⊓ (b.disjoint_average_norm_dist_bounds X).exi_108 t := fun t X => by
    have := b.comap t ⊤ X; rwa [top_inf_eq, b.image_top_eq_power hm] at this
  induction hS with
  | gen hU => exact h _ hU
  | bot => rw [b.local_image_bot, a'.box_parametrization_bot, int_102.Hom.app_bot, b.local_image_bot]
  | @inf ι _ A B _ _ h_arg_9163 h_arg_14040 =>
    rw [b.prime_map_inf, a'.log_quadratic_bound g (b.pure A).1.1 (b.pure B).1.1, h_arg_9163, h_arg_14040, int_102.Hom.app_inf, b.prime_map_inf]
  | @sup ι _ A B _ _ h_arg_9163 h_arg_14040 =>
    have hX := (b.pure A).1
    have hY := (b.pure B).1
    rw [b.lattice_span_sup, a'.exists_nsmul_mem_lattice_span g ((T.C ι).sup_mem hX.1 hY.1) (sup_le hX.2.1 hY.2.1), a'.sup g _
        hX.1 _ hY.1, h_arg_9163, h_arg_14040,
      int_102.Hom.app_sup, b.lattice_span_sup]
  | @map ι κ _ _ t A _ ih =>
    obtain ⟨c, t', hc, rfl⟩ := exists_unit_smul_integer_matrix t
    have hX := (b.pure A).1
    rw [(a.hom g).map_polynomial_action, (map_and_bound_smul_invariant hc _ _ ⊥).1, (map_and_bound_smul_invariant hc _ _ ⊥).1, b.local_subspace_map, b.local_subspace_map,
      a'.exists_nsmul_mem_lattice_span g (T.matrix_mem_1 _ _ hX.1) (map_le_pow_of_le_pow _ hX.2.1), a'.map g _ _ hX.1, ih]
  | @comap ι κ _ _ t B _ ih =>
    obtain ⟨c, t', hc, rfl⟩ := exists_unit_smul_integer_matrix t
    rw [(a.hom g).matrix_identity_2, (map_and_bound_smul_invariant hc _ ⊥ _).2, (map_and_bound_smul_invariant hc _ ⊥ _).2, h_loc_17304, h_loc_17304,
      a'.subspace_correspondence_inf_matrix g _ _ origin_mem_unit_cone_1 _ (b.pure B).1.1, a'.o, ih]
end AdmissibleSubobjectAction

theorem average_equivariant (hm : M.paired_integrals_eq_diagonal = 1) {Γ : Type} [Group Γ] (a : int_102.AdmissibleSubobjectAction Γ M.toint_102)
    (ha : ∀ g ι [Fintype ι] (S : M.Sub ι), Fin_101.eta_100 (M := M) ((a.hom g).app ι S) = Fin_101.eta_100 S) (a' : T.AdmissibleSubobjectAction Γ)
    {𝒰 : Set (M.Sub Unit)} (gen : ∀ (ι : Type) [Fintype ι], M.SubspaceDivisorData 𝒰 ι = Set.univ)
    (h : ∀ g, ∀ U ∈ 𝒰, a'.app g (b.disjoint_average_norm_dist_bounds U) = b.disjoint_average_norm_dist_bounds ((a.hom g).app Unit U)) (g : Γ) (S : M.Sub ι) :
    a'.app g (b.disjoint_average_norm_dist_bounds S) = b.disjoint_average_norm_dist_bounds ((a.hom g).app ι S) := by
  let P := fun F : M.Sub ι → T.Sub ι => (∀ S, F S ∈ T.C ι) ∧
    ∀ S S' (φ : ℕ), T.rel (F S) (T.exists_group_factorization φ (F S')) ≤ ENNReal.ofReal φ * M.rel S S'
  have key : ∀ F G, P F → P G → (∀ B, int_102.GeneratedSublattice 𝒰 ι B → F B = G B) → ∀ S, F S ≤ G S := by
    rintro F G ⟨hF, lF⟩ ⟨hG, length_sq_le⟩ e S
    refine le_of_forall_le_sup (hF S) (hG S) fun φ => T.strict (le_antisymm (ENNReal.le_of_forall_pos_le_add
        fun ε hε _ => ?_) bot_le)
    obtain ⟨δ, prime_bound_le, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ φ * δ ≤ ε := ⟨ε / (φ + 1), by positivity, by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [ε.coe_nonneg]⟩
    obtain ⟨B, hB, hd⟩ := (gen ι ▸ Set.mem_univ S : S ∈ M.SubspaceDivisorData 𝒰 ι) δ prime_bound_le
    have w : T.rel (T.exists_group_factorization φ (G B)) (T.exists_group_factorization φ (G S)) ≤ T.rel (G B) (T.exists_group_factorization φ (G S)) := by
      simpa [Closed_1.exists_group_factorization, sup_assoc] using RelativeSubmoduleMeasure.rel_finset_sup_le_integral _ (G B) (T.exists_group_factorization φ (G S)) (T.exists_uniform_valuation_bound_of_is_algebraic φ
          (T.o.pow ι))
    calc T.rel (F S) (T.exists_group_factorization φ (G S)) ≤ T.rel (F S) (T.exists_group_factorization φ (G B)) + T.rel (T.exists_group_factorization φ (G B)) (T.exists_group_factorization φ
        (G S)) :=
          RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _
      _ ≤ ENNReal.ofReal φ * M.rel S B + ENNReal.ofReal φ * M.rel B S :=
          add_le_add (e B hB ▸ lF S B φ) (w.trans (length_sq_le B S φ))
      _ ≤ 0 + ε := by
          rw [← mul_add, Fin_101.rel_eq_of_real, Fin_101.rel_eq_of_real, ← ENNReal.ofReal_add
            (Con_101.rel_nonneg _ _) (Con_101.rel_nonneg _ _), ← Con_101.derivation_correction_formula,
            ← ENNReal.ofReal_mul (by positivity), zero_add, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hd.le (by positivity)).trans hδ)
  have graded_generator_bound : P fun S => a'.app g (b.disjoint_average_norm_dist_bounds S) := ⟨fun S => a'.mem g _ (b.pure S).1.1, fun S S' φ => by
    dsimp only
    have hw := (T.C ι).sup_mem (b.pure S').1.1 (T.iterate_mem_ratio_closure φ _ origin_mem_unit_cone_1)
    rw [Closed_1.exists_group_factorization, ← a'.scaled_power_eq_sup g φ, ← a'.sup g _ (b.pure S').1.1 _ (T.iterate_mem_ratio_closure _ _ origin_mem_unit_cone_1), a'.rel g
        _ (b.pure S).1.1 _ hw]
    exact b.principal_basis_estimate S S' (Nat.cast_nonneg φ)⟩
  have coordinate_field_condition_reindex : P fun S => b.disjoint_average_norm_dist_bounds ((a.hom g).app ι S) := ⟨fun S => (b.pure _).1.1, fun S S' φ =>
    (b.principal_basis_estimate _ _ (Nat.cast_nonneg φ)).trans_eq (by rw [Fin_101.is_measure_preserving.rel (ha g)])⟩
  have e := fun B (hB : int_102.GeneratedSublattice 𝒰 ι B) => action_commutes_with_average b a a' g hm (h g) hB
  exact le_antisymm (key _ _ graded_generator_bound coordinate_field_condition_reindex e S) (key _ _ coordinate_field_condition_reindex graded_generator_bound (fun B hB => (e B hB).symm) S)
end PureSubobjectMap

end Ari_102
