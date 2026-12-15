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

theorem map_int_cast_one_matrix [DecidableEq ι] : cast_int_matrix ℚ (1 : Matrix ι ι ℤ) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one

theorem cast_int_matrix_zero : cast_int_matrix ℚ (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem rat_cast_matrix_mul [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : cast_int_matrix ℚ (s * t) = cast_int_matrix ℚ s * cast_int_matrix ℚ t :=
    Matrix.map_mul (f := Int.castRingHom ℚ)

theorem cast_complex_matrix_sub (s t : Matrix κ ι ℤ) : cast_int_matrix ℚ (s - t) = cast_int_matrix ℚ s - cast_int_matrix ℚ t :=
    Matrix.map_sub _ Int.cast_sub s t

theorem cast_int_matrix_zsmul (q : ℤ) (t : Matrix κ ι ℤ) : cast_int_matrix ℚ (q • t) = (q : ℚ) • cast_int_matrix ℚ t := by
  ext
  simp [cast_int_matrix]

theorem cast_int_matrix_from_cols_1 (t : Matrix κ ι ℤ) (t' : Matrix κ ι' ℤ) :
    cast_int_matrix ℚ (fromCols t t') = fromCols (cast_int_matrix ℚ t) (cast_int_matrix ℚ t') := by ext i (j | j) <;> rfl

theorem cast_int_matrix_from_rows (t : Matrix κ ι ℤ) (t' : Matrix κ' ι ℤ) :
    cast_int_matrix ℚ (fromRows t t') = fromRows (cast_int_matrix ℚ t) (cast_int_matrix ℚ t') := by ext (i | i) j <;> rfl

theorem cast_block_diagonal (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    cast_int_matrix ℚ (fromBlocks t 0 0 t') = fromBlocks (cast_int_matrix ℚ t) 0 0 (cast_int_matrix ℚ t') := by
  ext (i | i) (j | j) <;> simp [cast_int_matrix]

theorem cast_int_matrix_injective : Function.Injective (cast_int_matrix ℚ : Matrix κ ι ℤ → _) :=
    Matrix.map_injective Int.cast_injective

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem matrix_denominator_pos (t : Matrix κ ι ℚ) : 0 < rational_matrix_denominator t := Finset.prod_pos fun p _ => (t p.1 p.2).den_pos

theorem cast_clear_denominators (t : Matrix κ ι ℚ) : cast_int_matrix ℚ (clear_matrix_denominators t) = (rational_matrix_denominator t : ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩ : (t k i).den ∣ rational_matrix_denominator t :=
    Finset.dvd_prod_of_mem (fun p : κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have e : (rational_matrix_denominator t : ℚ) * t k i = ((c * (t k i).num : ℤ) : ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [clear_matrix_denominators, cast_int_matrix, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e, Rat.num_intCast]

theorem exists_local_integral_of_valuation_mem (t : Matrix κ ι ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ), q ≠ 0 ∧ cast_int_matrix ℚ u = (q : ℚ) • t :=
    ⟨rational_matrix_denominator t, clear_matrix_denominators t, by exact_mod_cast (matrix_denominator_pos t).ne', by rw [cast_clear_denominators, Int.cast_natCast]⟩

theorem exists_common_matrix_denominator_1 (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
    q ≠ 0 ∧ cast_int_matrix ℚ u = (q : ℚ) • t ∧ cast_int_matrix ℚ u' = (q : ℚ) • t' := by
  obtain ⟨q, u, hq, hu⟩ := exists_local_integral_of_valuation_mem t
  obtain ⟨q', u', hq', hu'⟩ := exists_local_integral_of_valuation_mem t'
  refine ⟨q * q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩ <;>
    simp [cast_int_matrix_zsmul, hu, hu', smul_smul, mul_comm]

private theorem mem_bot_iff_eq_zero_2 {R : Type} [CommRing R] {M : int_102.{0} R} {x : κ → M.W} :
    x ∈ (⊥ : M.Sub κ).1 ↔ x = 0 :=
  Submodule.mem_bot R

omit [Fintype κ] [Fintype κ'] in
private theorem sum_elim_eq_zero_iff {W : Type} [Zero W] {a : κ → W} {b : κ' → W} :
    Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]

private theorem map_eq_of_action_eq {R : Type} [CommRing R] {M : int_102.{0} R} {t t' : Matrix κ ι R}
    (h : arithmeticAction_1 M.W t = arithmeticAction_1 M.W t') (X : M.Sub ι) : X.map t = X.map t' :=
  Subtype.ext (by rw [coe_map_eq_map_arithmetic_action, coe_map_eq_map_arithmetic_action, h])

section Ring
variable {R : Type} [CommRing R] {M : int_102.{0} R} {X : M.Sub ι} {t t' : Matrix κ ι R}

theorem arithmetic_action_eq_of_difference_trivial (h : X ≤ exi_108 (t - t') ⊥) {x} (hx : x ∈ X.1) : arithmeticAction_1 M.W t x = arithmeticAction_1 M.W t' x := by
  exact sub_eq_zero.1 <| (matrix_action_sub t t' x).symm.trans <| mem_bot_iff_eq_zero_2.1 ((show X.1 ≤ _ from h) hx)

theorem submodule_map_congr (h : X ≤ exi_108 (t - t') ⊥) : X.map t = X.map t' := int_102.Sub.ext fun y => by
  simp only [variable_pow_eq_sum_iff_map]
  exact exists_congr fun x => and_congr_right fun hx => by rw [arithmetic_action_eq_of_difference_trivial h hx]

theorem scheme_hom_ker_eq (h : X ≤ exi_108 (t - t') ⊥) : X ⊓ exi_108 t ⊥ = X ⊓ exi_108 t' ⊥ := int_102.Sub.ext fun x => by
  simp only [inf_val, Submodule.mem_inf, mem_matrix_preimage_iff, mem_bot_iff_eq_zero_2]
  exact and_congr_right fun hx => by rw [arithmetic_action_eq_of_difference_trivial h hx]

theorem comap_block_projection_eq_inf [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    (X.sum_index_submodule X' ⊓ exi_108 (fromCols t t') ⊥).map (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) =
      X' ⊓ exi_108 t' (X.map t) := int_102.Sub.ext fun y => by
  simp only [variable_pow_eq_sum_iff_map, inf_val, Submodule.mem_inf, mem_matrix_preimage_iff, mem_sum_index_submodule_iff, mem_bot_iff_eq_zero_2, arithmetic_action_from_cols,
    zero_matrix_action, one_matrix_action, zero_add]
  constructor
  · rintro ⟨z, ⟨⟨hl, hr⟩, h0⟩, rfl⟩
    exact ⟨hr, _, X.1.neg_mem hl, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right h0⟩
  · rintro ⟨hy, x, hx, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem hx, hy⟩, ?_⟩, rfl⟩
    show arithmeticAction_1 M.W t (-x) + arithmeticAction_1 M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]

theorem sum_index_inf_block_kernels [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    X.sum_index_submodule X' ⊓ exi_108 (fromCols t t') ⊥ ⊓ exi_108 (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) ⊥ =
      (X ⊓ exi_108 t ⊥).sum_index_submodule ⊥ := int_102.Sub.ext fun z => by
  simp only [inf_val, Submodule.mem_inf, mem_matrix_preimage_iff, mem_sum_index_submodule_iff, mem_bot_iff_eq_zero_2, arithmetic_action_from_cols, zero_matrix_action,
    one_matrix_action, zero_add]
  constructor
  · rintro ⟨⟨⟨hl, -⟩, h0⟩, hr⟩
    exact ⟨⟨hl, by simpa [hr] using h0⟩, hr⟩
  · rintro ⟨⟨hl, h0⟩, hr⟩
    exact ⟨⟨⟨hl, by simp [hr]⟩, by simp [hr, h0]⟩, hr⟩

theorem sum_index_inf_block_kernel (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ' ι' R) :
    X.sum_index_submodule X' ⊓ exi_108 (fromBlocks t 0 0 t') ⊥ = (X ⊓ exi_108 t ⊥).sum_index_submodule (X' ⊓ exi_108 t' ⊥) := int_102.Sub.ext fun z => by
  simp only [inf_val, Submodule.mem_inf, mem_matrix_preimage_iff, mem_sum_index_submodule_iff, mem_bot_iff_eq_zero_2, matrix_action_from_blocks, zero_matrix_action,
    add_zero, zero_add, sum_elim_eq_zero_iff]
  exact and_and_and_comm
end Ring

variable {A : DenseRationalPlaceSystem} {S : A.M.Sub ι}

theorem binary_monomial_row_succ {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : cast_int_matrix ℚ u = q • t)
    (S : A.M.Sub ι) : prime_degree_bounds_map_cast_int_matrix u S = S.map t := by
  show S.map (cast_int_matrix ℚ u) = _
  rw [h]
  refine le_antisymm (map_smul_le q t S) ?_
  simpa [smul_smul, inv_mul_cancel₀ hq] using map_smul_le q⁻¹ (q • t) S

theorem inf_binary_row_kernel {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : cast_int_matrix ℚ u = q • t)
    (S : A.M.Sub ι) : local_bound_matrix_image u S = S ⊓ exi_108 t ⊥ := by
  show S ⊓ exi_108 (cast_int_matrix ℚ u) ⊥ = _
  rw [h]
  congr 1
  exact int_102.Sub.ext fun x => by simp only [mem_matrix_preimage_iff, mem_bot_iff_eq_zero_2, matrix_action_smul, smul_eq_zero, hq, false_or]

theorem arithmetic_action_mul_image (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : prime_degree_bounds_map_cast_int_matrix (s * t) S = prime_degree_bounds_map_cast_int_matrix s (prime_degree_bounds_map_cast_int_matrix t S) := by
  show S.map (cast_int_matrix ℚ (s * t)) = (S.map (cast_int_matrix ℚ t)).map (cast_int_matrix ℚ s)
  rw [int_102.Sub.ring_map_comp_compatible, rat_cast_matrix_mul]

theorem local_matrix_image_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    prime_degree_bounds_map_cast_int_matrix t (local_bound_matrix_image (s * t) S) = local_bound_matrix_image s (prime_degree_bounds_map_cast_int_matrix t S) := by
  show (S ⊓ exi_108 (cast_int_matrix ℚ (s * t)) ⊥).map (cast_int_matrix ℚ t) = S.map (cast_int_matrix ℚ t) ⊓ exi_108 (cast_int_matrix ℚ s) ⊥
  rw [rat_cast_matrix_mul, ← matrix_pullback_comp, map_inf_comap]

theorem matrix_kernel_intersection (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : local_bound_matrix_image t (local_bound_matrix_image (s * t) S) = local_bound_matrix_image t S := by
  have h : exi_108 (cast_int_matrix ℚ t) (⊥ : A.M.Sub κ) ≤ exi_108 (cast_int_matrix ℚ (s * t)) ⊥ := by
    rw [rat_cast_matrix_mul, ← int_102.Sub.matrix_pullback_comp]
    exact int_102.Sub.monotone_setoid_comap _ bot_le
  show S ⊓ exi_108 (cast_int_matrix ℚ (s * t)) ⊥ ⊓ exi_108 (cast_int_matrix ℚ t) ⊥ = S ⊓ exi_108 (cast_int_matrix ℚ t) ⊥
  rw [inf_assoc, inf_eq_right.2 h]

omit [Fintype κ] in
theorem permutation_matrix_action (e : ι ≃ κ) (x : ι → A.M.W) : arithmeticAction_1 A.M.W (reindexing_matrix ℚ e) x = fun k => x (e.symm k) := by
  classical
  rw [show reindexing_matrix ℚ e = complexity_select_option ℚ e.symm from
      funext₂ fun _ _ => if_congr e.eq_symm_apply.symm rfl rfl, action_select_eq_comp]
  rfl

theorem mem_reindex_iff {e : ι ≃ κ} {x : κ → A.M.W} : x ∈ (exists_perm_iff_constant_on_classes e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  show x ∈ (S.map (reindexing_matrix ℚ e)).1 ↔ _
  simp only [variable_pow_eq_sum_iff_map, permutation_matrix_action]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨_, h, by simp⟩⟩

theorem projection_action_eq_comp_inl (x : ι ⊕ κ → A.M.W) : arithmeticAction_1 A.M.W (cast_int_matrix ℚ (left_projection_matrix ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [binary_map_apply_eq_sum, cast_int_matrix, left_projection_matrix]

omit [Fintype ι] in
theorem right_inclusion_matrix_action (x : κ → A.M.W) : arithmeticAction_1 A.M.W (cast_int_matrix ℚ (inr_matrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  funext j
  cases j with
  | inl i => simp [binary_map_apply_eq_sum, cast_int_matrix, inr_matrix]
  | inr j =>
    rw [binary_map_apply_eq_sum, Finset.sum_eq_single j (fun b _ hb => by
        have : (Sum.inr j : ι ⊕ κ) ≠ .inr b := fun h => hb (Sum.inr_injective h).symm
        simp [cast_int_matrix, inr_matrix, this]) fun h => absurd (Finset.mem_univ _) h]
    simp [cast_int_matrix, inr_matrix]

omit [Fintype ι] [Fintype κ] in
theorem sum_elim_restrict {W : Type} (x : ι ⊕ κ → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x :=
    Sum.elim_comp_inl_inr x

theorem left_projection_image_eq (X : A.M.Sub (ι ⊕ κ)) : local_bound_matrix_image (left_projection_matrix ι κ) X = is_big_o_finset_sum ⊥ (flat X) := int_102.Sub.ext fun x => by
  show x ∈ (X ⊓ exi_108 (cast_int_matrix ℚ (left_projection_matrix ι κ)) ⊥).1 ↔
    x ∈ ((⊥ : A.M.Sub ι).sum_index_submodule (exi_108 (cast_int_matrix ℚ (inr_matrix ι κ)) X)).1
  simp only [inf_val, Submodule.mem_inf, mem_matrix_preimage_iff, mem_sum_index_submodule_iff, mem_bot_iff_eq_zero_2, projection_action_eq_comp_inl, right_inclusion_matrix_action]
  rw [and_comm]
  exact and_congr_right fun h0 => by rw [← h0, sum_elim_restrict]

theorem right_inclusion_image_eq_sum (X : A.M.Sub κ) : prime_degree_bounds_map_cast_int_matrix (inr_matrix ι κ) X = is_big_o_finset_sum ⊥ X := int_102.Sub.ext fun y => by
  show y ∈ (X.map (cast_int_matrix ℚ (inr_matrix ι κ))).1 ↔ y ∈ ((⊥ : A.M.Sub ι).sum_index_submodule X).1
  simp only [variable_pow_eq_sum_iff_map, right_inclusion_matrix_action, mem_sum_index_submodule_iff, mem_bot_iff_eq_zero_2]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨rfl, hx⟩, fun ⟨h0, hx⟩ => ⟨_, hx, by rw [← h0, sum_elim_restrict]⟩⟩

theorem map_submatrix_reindex (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (exists_perm_iff_constant_on_classes e S).map (t.submatrix f.symm e.symm) = exists_perm_iff_constant_on_classes f (S.map t) := by
  show (S.map (reindexing_matrix ℚ e)).map _ = (S.map t).map (reindexing_matrix ℚ f)
  rw [int_102.Sub.ring_map_comp_compatible, int_102.Sub.ring_map_comp_compatible]
  refine map_eq_of_action_eq (LinearMap.ext fun x => ?_) S
  rw [matrix_mul_action_eq_comp_apply, matrix_mul_action_eq_comp_apply, permutation_matrix_action, permutation_matrix_action, arithmetic_action_submatrix]
  funext k
  simp [Function.comp_def]

theorem reindex_inf_kernel (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    exists_perm_iff_constant_on_classes e S ⊓ exi_108 (t.submatrix f.symm e.symm) ⊥ = exists_perm_iff_constant_on_classes e (S ⊓ exi_108 t ⊥) := int_102.Sub.ext fun z => by
  simp only [inf_val, Submodule.mem_inf, mem_reindex_iff, mem_matrix_preimage_iff, mem_bot_iff_eq_zero_2, arithmetic_action_submatrix, Equiv.symm_symm,
    Function.comp_def]
  exact and_congr_right fun _ =>
    ⟨fun h => funext fun k => by simpa using congrFun h (f k), fun h => funext fun k => by simp [h]⟩

theorem rank_reindex_1 (e : ι ≃ κ) (S : A.M.Sub ι) : Fin_101.eta_100 (exists_perm_iff_constant_on_classes e S) = Fin_101.eta_100 S := by
  have hk : S ⊓ exi_108 (reindexing_matrix ℚ e) ⊥ = ⊥ := int_102.Sub.ext fun x => by
    simp only [inf_val, Submodule.mem_inf, mem_matrix_preimage_iff, mem_bot_iff_eq_zero_2, permutation_matrix_action]
    exact ⟨fun ⟨_, h⟩ => funext fun i => by simpa using congrFun h (e i),
      fun h => ⟨by simp [h], by rw [h]; rfl⟩⟩
  rw [Fin_101.weight_eq_map_add_inf_ker (reindexing_matrix ℚ e) S, hk, Fin_101.bottom_weight_eq_zero, add_zero]

variable (d : SubspaceDegree A)

private theorem degree_step_eq_zero_outside {U : A.M.Sub Unit} (h : U ∈ A.arithmetic_bounds_of_common_scale)
    (h' : Real.binEntropy (Fin_101.eta_100 U) = 0) : d.deg U = 0 :=
  le_antisymm (d.nonpos U (generated_sublattice_of_mem h)) (by simpa [h'] using d.step U h)

theorem degree_reindex (e : ι ≃ κ) (hS : A.GeneratedSublattice S) {T : A.M.Sub κ} (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [show T = exists_perm_iff_constant_on_classes e S from int_102.Sub.ext fun x => by rw [h, mem_reindex_iff]]
  exact d.reindex e S hS

theorem degree_eq_zero_of_empty [IsEmpty ι] (S : A.M.Sub ι) : d.deg S = 0 := by
  have all : ∀ {κ : Type} [Fintype κ] [IsEmpty κ] (T : A.M.Sub κ) (y : κ → A.M.W), y ∈ T.1 :=
    fun T y => Subsingleton.elim 0 y ▸ T.1.zero_mem
  have hS : S = ⊥ := int_102.Sub.ext fun x => iff_of_true (all _ _) (all _ _)
  have h := degree_reindex d (Equiv.sumEmpty ι ι) (generated_sublattice_combine generated_sublattice_bot_1 generated_sublattice_bot_1) (T := S) fun x =>
    iff_of_true (all _ _) (all _ _)
  rw [d.sum_index_submodule _ _ generated_sublattice_bot_1 generated_sublattice_bot_1, ← hS] at h
  linarith

theorem degree_product_eq_sum (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.GeneratedSublattice (S j)) →
    d.deg (wei_100 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option
    (P := fun J [Fintype J] => ∀ S : J → A.M.Sub ι, (∀ j, A.GeneratedSublattice (S j)) →
      d.deg (wei_100 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro α β _ e ih S hS
    let _ := Fintype.ofEquiv β e.symm
    rw [degree_reindex d ((Equiv.refl ι).prodCongr e) (generated_sublattice_weighted_product_1 fun a => hS (e a)) fun x => by
        simp only [mem_weighted_product_iff]
        exact ⟨fun h a => h (e a), fun h b => by simpa using h (e.symm b)⟩,
      ih _ fun a => hS (e a)]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro S _
    simp [degree_eq_zero_of_empty]
  · intro α _ ih S hS
    let e : (ι × α) ⊕ ι ≃ ι × Option α :=
      ⟨Sum.elim (fun p => (p.1, some p.2)) fun i => (i, none),
        fun p => p.2.elim (.inr p.1) fun a => .inl (p.1, a),
        by rintro (⟨_, _⟩ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩
    rw [degree_reindex d e (generated_sublattice_combine (generated_sublattice_weighted_product_1 fun a => hS (some a)) (hS none)) fun x => by
        simp only [mem_weighted_product_iff, mem_sum_index_submodule_iff, Option.forall]
        exact and_comm,
      d.sum_index_submodule _ _ (generated_sublattice_weighted_product_1 fun a => hS (some a)) (hS none), ih _ fun a => hS (some a),
      Fintype.sum_option]
    ring

theorem sum_transform_degree {U : ι → A.M.Sub Unit} (h : ∀ j, A.GeneratedSublattice (U j)) : d.deg (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = ∑ j, d.deg (U j) := by
  rw [degree_reindex d (Equiv.punitProd ι) (generated_sublattice_weighted_product_1 h) fun x => by rw [weighted_atlas_transform.mem_coordinate_product_iff, mem_weighted_product_iff]; rfl,
    degree_product_eq_sum d ι U h]

theorem degree_bound_of_coordinates_mem : d.deg (⊥ : A.M.Sub ι) = 0 := by
  rw [← weighted_atlas_transform.submodule_sum_bot (J := ι), sum_transform_degree d fun _ => generated_sublattice_bot_1]
  exact Finset.sum_eq_zero fun _ _ =>
    degree_step_eq_zero_outside d (bottom_satisfies_arithmetic_bounds A) (by rw [Fin_101.bottom_weight_eq_zero, Real.binEntropy_zero])

theorem degree_top_1 : d.deg (⊤ : A.M.Sub ι) = 0 := by
  rw [← weighted_atlas_transform.product_top_eq_top (J := ι), sum_transform_degree d fun _ => generated_sublattice_top_1]
  refine Finset.sum_eq_zero fun _ _ => degree_step_eq_zero_outside d (top_mem_place_system A) ?_
  rw [Fin_101.rank_top_eq_card, A.mass, Fintype.card_unit, Nat.cast_one, one_mul, Real.binEntropy_one]

end has_hilbert_growth
end Ari_102
