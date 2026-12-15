module

public import P.CompactChartDensityGluing_M69642
public import P.ImageTopEqPower_M50779
public import P.PowUnit_M60539
public import P.RatioMultiplierMono_M87874
import P.ExistsBoundedLocalIdealExpansion_M19127

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace has_hilbert_growth
open DenseRationalPlaceSystem int_102.Sub Matrix
variable {ι ι' κ κ' μ : Type}

theorem map_int_cast_one_matrix [DecidableEq ι] : cast_int_matrix ℚ (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem cast_int_matrix_zero : cast_int_matrix ℚ (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem rat_cast_matrix_mul [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : cast_int_matrix ℚ (s * t) = cast_int_matrix ℚ s * cast_int_matrix ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

theorem cast_complex_matrix_sub (s t : Matrix κ ι ℤ) : cast_int_matrix ℚ (s - t) = cast_int_matrix ℚ s - cast_int_matrix ℚ t := Matrix.map_sub _ Int.cast_sub _ _

theorem cast_int_matrix_zsmul (q : ℤ) (t : Matrix κ ι ℤ) : cast_int_matrix ℚ (q • t) = (q : ℚ) • cast_int_matrix ℚ t := by ext; simp

theorem cast_int_matrix_from_cols_1 (t : Matrix κ ι ℤ) (t' : Matrix κ ι' ℤ) :
    cast_int_matrix ℚ (fromCols t t') = fromCols (cast_int_matrix ℚ t) (cast_int_matrix ℚ t') := Matrix.fromCols_map _ _ _

theorem cast_int_matrix_from_rows (t : Matrix κ ι ℤ) (t' : Matrix κ' ι ℤ) :
    cast_int_matrix ℚ (fromRows t t') = fromRows (cast_int_matrix ℚ t) (cast_int_matrix ℚ t') := Matrix.fromRows_map _ _ _

theorem cast_block_diagonal (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    cast_int_matrix ℚ (fromBlocks t 0 0 t') = fromBlocks (cast_int_matrix ℚ t) 0 0 (cast_int_matrix ℚ t') := by
  simp [cast_int_matrix, Matrix.fromBlocks_map]

theorem cast_int_matrix_injective : Function.Injective (cast_int_matrix ℚ : Matrix κ ι ℤ → _) := Matrix.map_injective Int.cast_injective

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem matrix_denominator_pos (t : Matrix κ ι ℚ) : 0 < rational_matrix_denominator t := Finset.prod_pos fun _ _ => Rat.den_pos _

theorem cast_clear_denominators (t : Matrix κ ι ℚ) : cast_int_matrix ℚ (clear_matrix_denominators t) = (rational_matrix_denominator t : ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩ : (t k i).den ∣ rational_matrix_denominator t :=
    Finset.dvd_prod_of_mem (fun p : κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have int : (rational_matrix_denominator t : ℚ) * t k i = ((c * (t k i).num : ℤ) : ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [map_apply, clear_matrix_denominators, Matrix.smul_apply, smul_eq_mul, int, Rat.num_intCast]

theorem exists_local_integral_of_valuation_mem (t : Matrix κ ι ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ), q ≠ 0 ∧ cast_int_matrix ℚ u = (q : ℚ) • t :=
  ⟨rational_matrix_denominator t, clear_matrix_denominators t, by exact_mod_cast (matrix_denominator_pos t).ne', by exact_mod_cast cast_clear_denominators t⟩

theorem exists_common_matrix_denominator_1 (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
    q ≠ 0 ∧ cast_int_matrix ℚ u = (q : ℚ) • t ∧ cast_int_matrix ℚ u' = (q : ℚ) • t' := by
  obtain ⟨q, u, hq, h⟩ := exists_local_integral_of_valuation_mem t
  obtain ⟨q', u', hq', h'⟩ := exists_local_integral_of_valuation_mem t'
  refine ⟨q * q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩
  · rw [cast_int_matrix_zsmul, h, smul_smul, Int.cast_mul, mul_comm]
  · rw [cast_int_matrix_zsmul, h', smul_smul, Int.cast_mul]

section Ring
variable {R : Type} [CommRing R] {M : int_102.{0} R} {X : M.Sub ι} {t t' : Matrix κ ι R}

theorem arithmetic_action_eq_of_difference_trivial (h : X ≤ exi_108 (t - t') ⊥) {x} (hx : x ∈ X.1) : arithmeticAction_1 M.W t x = arithmeticAction_1 M.W t' x := by
  have := mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 (h hx))
  rwa [matrix_action_sub, sub_eq_zero] at this

theorem submodule_map_congr (h : X ≤ exi_108 (t - t') ⊥) : X.map t = X.map t' :=
  ext_apply_of_mem fun _ => exists_congr fun _ => and_congr_right fun hx => by rw [arithmetic_action_eq_of_difference_trivial h hx]

theorem scheme_hom_ker_eq (h : X ≤ exi_108 (t - t') ⊥) : X ⊓ exi_108 t ⊥ = X ⊓ exi_108 t' ⊥ :=
  ext_apply_of_mem fun _ => and_congr_right fun hx => mem_matrix_preimage_iff.trans (arithmetic_action_eq_of_difference_trivial h hx ▸ mem_matrix_preimage_iff.symm)

theorem comap_block_projection_eq_inf [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    (X.sum_index_submodule X' ⊓ exi_108 (fromCols t t') ⊥).map (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) =
      X' ⊓ exi_108 t' (X.map t) := ext_apply_of_mem fun y => by
  simp only [variable_pow_eq_sum_iff_map, mem_inf_iff_1, mem_sum_index_submodule_iff, mem_matrix_preimage_iff, mem_bot_of_empty_variables, arithmetic_action_from_cols, zero_matrix_action, one_matrix_action, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, e⟩, rfl⟩
    exact ⟨h', _, X.1.neg_mem h, by rw [map_neg, neg_eq_iff_add_eq_zero, e]⟩
  · rintro ⟨h', x, h, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem h, h'⟩, ?_⟩, rfl⟩
    change arithmeticAction_1 M.W t (-x) + arithmeticAction_1 M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]

theorem sum_index_inf_block_kernels [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    X.sum_index_submodule X' ⊓ exi_108 (fromCols t t') ⊥ ⊓ exi_108 (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) ⊥ =
      (X ⊓ exi_108 t ⊥).sum_index_submodule ⊥ := ext_apply_of_mem fun x => by
  simp only [mem_inf_iff_1, mem_sum_index_submodule_iff, mem_matrix_preimage_iff, mem_bot_of_empty_variables, arithmetic_action_from_cols, zero_matrix_action, one_matrix_action, zero_add]
  refine and_congr_left fun e => ?_
  simp only [e, map_zero, add_zero, X'.1.zero_mem, and_true]

theorem sum_index_inf_block_kernel (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ' ι' R) :
    X.sum_index_submodule X' ⊓ exi_108 (fromBlocks t 0 0 t') ⊥ = (X ⊓ exi_108 t ⊥).sum_index_submodule (X' ⊓ exi_108 t' ⊥) := ext_apply_of_mem fun x => by
  simp only [mem_inf_iff_1, mem_sum_index_submodule_iff, mem_matrix_preimage_iff, mem_bot_of_empty_variables, matrix_action_from_blocks, zero_matrix_action, add_zero, zero_add,
    funext_iff (f := Sum.elim _ _), Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  exact and_and_and_comm.trans (and_congr (and_congr_right fun _ => funext_iff.symm)
    (and_congr_right fun _ => funext_iff.symm))
end Ring

variable {A : DenseRationalPlaceSystem} {S : A.M.Sub ι}

theorem binary_monomial_row_succ {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : cast_int_matrix ℚ u = q • t)
    (S : A.M.Sub ι) : prime_degree_bounds_map_cast_int_matrix u S = S.map t := by rw [prime_degree_bounds_map_cast_int_matrix, h, map_unit_smul hq.isUnit]

theorem inf_binary_row_kernel {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : cast_int_matrix ℚ u = q • t)
    (S : A.M.Sub ι) : local_bound_matrix_image u S = S ⊓ exi_108 t ⊥ := by rw [local_bound_matrix_image, h, matrix_map_unit_smul hq.isUnit]

theorem arithmetic_action_mul_image (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : prime_degree_bounds_map_cast_int_matrix (s * t) S = prime_degree_bounds_map_cast_int_matrix s (prime_degree_bounds_map_cast_int_matrix t S) := by
  rw [prime_degree_bounds_map_cast_int_matrix, rat_cast_matrix_mul, ← int_102.Sub.ring_map_comp_compatible]

theorem local_matrix_image_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    prime_degree_bounds_map_cast_int_matrix t (local_bound_matrix_image (s * t) S) = local_bound_matrix_image s (prime_degree_bounds_map_cast_int_matrix t S) := by rw [local_bound_matrix_image, rat_cast_matrix_mul, ← matrix_pullback_comp, prime_degree_bounds_map_cast_int_matrix, map_inf_comap]

theorem matrix_kernel_intersection (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : local_bound_matrix_image t (local_bound_matrix_image (s * t) S) = local_bound_matrix_image t S := by
  rw [local_bound_matrix_image, local_bound_matrix_image, rat_cast_matrix_mul, ← matrix_pullback_comp, inf_assoc, ← comap_inf_1, inf_bot_eq]

omit [Fintype κ] in
theorem permutation_matrix_action (e : ι ≃ κ) (x : ι → A.M.W) : arithmeticAction_1 A.M.W (reindexing_matrix ℚ e) x = fun k => x (e.symm k) :=
  matrix_action_eq_reindex e.symm _ (fun k => by simp [reindexing_matrix]) (fun k i h => by simp [reindexing_matrix, ← Equiv.eq_symm_apply, h]) x

theorem mem_reindex_iff {e : ι ≃ κ} {x : κ → A.M.W} : x ∈ (exists_perm_iff_constant_on_classes e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [permutation_matrix_action] using hz
  · exact fun h => ⟨_, h, by simp [permutation_matrix_action]⟩

theorem projection_action_eq_comp_inl (x : ι ⊕ κ → A.M.W) : arithmeticAction_1 A.M.W (cast_int_matrix ℚ (left_projection_matrix ι κ)) x = fun i => x (.inl i) :=
  matrix_action_eq_reindex Sum.inl _ (fun k => by simp [left_projection_matrix]) (fun k i h => by simp [left_projection_matrix, h]) x

omit [Fintype ι] in
theorem right_inclusion_matrix_action (x : κ → A.M.W) : arithmeticAction_1 A.M.W (cast_int_matrix ℚ (inr_matrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  ext (i | k) <;> simp [binary_map_apply_eq_sum, inr_matrix]

omit [Fintype ι] [Fintype κ] in
theorem sum_elim_restrict {W : Type} (x : ι ⊕ κ → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

theorem left_projection_image_eq (X : A.M.Sub (ι ⊕ κ)) : local_bound_matrix_image (left_projection_matrix ι κ) X = is_big_o_finset_sum ⊥ (flat X) := ext_apply_of_mem fun x => by
  simp only [mem_inf_iff_1, mem_matrix_preimage_iff, mem_sum_index_submodule_iff, mem_bot_of_empty_variables, projection_action_eq_comp_inl, right_inclusion_matrix_action]
  rw [and_comm]
  refine and_congr_right fun h => ?_
  rw [← h, sum_elim_restrict]

theorem right_inclusion_image_eq_sum (X : A.M.Sub κ) : prime_degree_bounds_map_cast_int_matrix (inr_matrix ι κ) X = is_big_o_finset_sum ⊥ X := ext_apply_of_mem fun y => by
  simp only [variable_pow_eq_sum_iff_map, mem_sum_index_submodule_iff, mem_bot_of_empty_variables, right_inclusion_matrix_action]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨e, h⟩
    exact ⟨_, h, by rw [← e, sum_elim_restrict]⟩

theorem map_submatrix_reindex (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (exists_perm_iff_constant_on_classes e S).map (t.submatrix f.symm e.symm) = exists_perm_iff_constant_on_classes f (S.map t) := by
  refine Subtype.ext ?_
  simp only [coe_map_eq_map_arithmetic_action, ← Submodule.map_comp]
  congr 1
  ext1 x
  simp [permutation_matrix_action, arithmetic_action_submatrix, Function.comp_def]

theorem reindex_inf_kernel (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    exists_perm_iff_constant_on_classes e S ⊓ exi_108 (t.submatrix f.symm e.symm) ⊥ = exists_perm_iff_constant_on_classes e (S ⊓ exi_108 t ⊥) := ext_apply_of_mem fun x => by
  simp only [mem_inf_iff_1, mem_reindex_iff, mem_matrix_preimage_iff, mem_bot_of_empty_variables, arithmetic_action_submatrix, Equiv.symm_symm, funext_iff, Function.comp_def,
    Pi.zero_apply]
  exact and_congr_right fun _ => f.symm.forall_congr_right (q := fun k => arithmeticAction_1 A.M.W t (fun i => x (e i)) k = 0)

theorem rank_reindex_1 (e : ι ≃ κ) (S : A.M.Sub ι) : Fin_101.eta_100 (exists_perm_iff_constant_on_classes e S) = Fin_101.eta_100 S := by
  have : S ⊓ exi_108 (reindexing_matrix ℚ e) ⊥ = ⊥ := le_bot_iff.1 fun x hx => by
    have h := mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 hx.2)
    rw [permutation_matrix_action] at h
    exact funext fun i => by simpa using congrFun h (e i)
  rw [Fin_101.weight_eq_map_add_inf_ker (reindexing_matrix ℚ e) S, this, Fin_101.bottom_weight_eq_zero, add_zero]

variable (d : SubspaceDegree A)

theorem degree_reindex (e : ι ≃ κ) (hS : A.GeneratedSublattice S) {T : A.M.Sub κ} (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [← d.reindex e S hS]
  exact congrArg _ (ext_apply_of_mem fun x => (h x).trans mem_reindex_iff.symm)

theorem degree_eq_zero_of_empty [IsEmpty ι] (S : A.M.Sub ι) : d.deg S = 0 := by
  have hS : A.GeneratedSublattice S := sub_eq_of_is_empty ⊥ S ▸ generated_sublattice_bot_1
  have h := d.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (generated_sublattice_combine hS hS)
  rw [sub_eq_of_is_empty (exists_perm_iff_constant_on_classes _ _) S, d.sum_index_submodule S S hS hS] at h
  linarith

theorem degree_product_eq_sum (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.GeneratedSublattice (S j)) →
    d.deg (wei_100 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι, (∀ j, A.GeneratedSublattice (S j)) →
    d.deg (wei_100 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine degree_reindex d ((Equiv.refl ι).prodCongr e) (generated_sublattice_weighted_product_1 fun j => hS (e j)) fun x => ?_
    rw [mem_weighted_product_iff, mem_weighted_product_iff]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (degree_eq_zero_of_empty d _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.GeneratedSublattice (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← d.sum_index_submodule _ _ (hS none) (generated_sublattice_weighted_product_1 hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine degree_reindex d e (generated_sublattice_combine (hS none) (generated_sublattice_weighted_product_1 hS')) fun x => ?_
    rw [mem_weighted_product_iff, mem_sum_index_submodule_iff, mem_weighted_product_iff, Option.forall]
    rfl

theorem sum_transform_degree {U : ι → A.M.Sub Unit} (h : ∀ j, A.GeneratedSublattice (U j)) : d.deg (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = ∑ j, d.deg (U j) := by
  rw [← degree_product_eq_sum d ι U h]
  refine degree_reindex d (Equiv.uniqueProd ι Unit) (generated_sublattice_weighted_product_1 h) fun x => ?_
  rw [weighted_atlas_transform.mem_coordinate_product_iff, mem_weighted_product_iff]
  rfl

theorem degree_bound_of_coordinates_mem : d.deg (⊥ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊥ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ generated_sublattice_bot_1) (by
    simpa [Fin_101.bottom_weight_eq_zero] using d.step ⊥ A.bottom_satisfies_arithmetic_bounds)
  have e : (⊥ : A.M.Sub ι) = weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun _ => ⊥ := ext_apply_of_mem fun x => by
    simp only [weighted_atlas_transform.mem_coordinate_product_iff, mem_bot_of_empty_variables, funext_iff, forall_const, Pi.zero_apply]
  rw [e, sum_transform_degree d fun _ => generated_sublattice_bot_1, unit, Finset.sum_const_zero]

theorem degree_top_1 : d.deg (⊤ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊤ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ generated_sublattice_top_1) (by
    simpa [Fin_101.rank_top_eq_card, A.mass] using d.step ⊤ A.top_mem_place_system)
  have e : (⊤ : A.M.Sub ι) = weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun _ => ⊤ := ext_apply_of_mem fun x => by
    simp only [weighted_atlas_transform.mem_coordinate_product_iff, subfield_condition_top, implies_true]
  rw [e, sum_transform_degree d fun _ => generated_sublattice_top_1, unit, Finset.sum_const_zero]

end has_hilbert_growth
end Ari_102
