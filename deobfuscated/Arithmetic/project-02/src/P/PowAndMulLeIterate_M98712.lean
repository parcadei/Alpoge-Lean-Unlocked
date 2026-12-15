module
public import P.EvaluateIndexedCoordinates_M62515
public import P.DerivationTangent_M31915
public import P.Jump_M35996
public import P.ExistsAnalyticInverseAdd_M16151
public import P.AdjoinEqTopOfConsecutiveOrders_M71365
public import P.ResidueCongrMul_M43385
import P.AevalSmulOfHomogeneous_M19194
import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace EffectiveForm_1
open w_arith.V.EffectiveForm_1 pointed_polynomial_specialization_condition

private theorem pow_and_mul_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {g r n m : ℕ} (hr : r + 1 ≤ m)
    (hg : g ≤ m) (hn : n ≤ r) : ((r + 2) * 2 ^ (g + 1)) ^ n ≤ G^[2] m ∧ g * n ≤ G^[2] m := by
  have h1 : (r + 2) * 2 ^ (g + 1) ≤ G^[1] m := by
    calc (r + 2) * 2 ^ (g + 1) ≤ (m + 2) * (m + 2) ^ (m + 1) :=
          Nat.mul_le_mul (by omega)
            ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = (m + 2) ^ (m + 2) := by ring
      _ ≤ G^[1] m := hG.2 m
  have h2 : n ≤ G^[1] m := (by omega : n ≤ m).trans (hG.le_iterate_of_growth 1 m)
  exact ⟨hG.pow_le_span_bounded_monomials h1 h2, hG.mat_101 (hg.trans (hG.le_iterate_of_growth 1 m)) h2⟩

section PolynomialSpecializationData
variable {r : ℕ} {B : Finset (Fin (r + 1))} {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k]
  {θ : k} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ}

open Classical in
private theorem PolynomialSpecializationData.matrix_size_bound_15 (hG : Num_100 G) (h_loc_23921 : Pol_100.EquivariantRadialContraction G)
    (intermediate_field_matrix_condition_8 : PolynomialSpecializationData G θ ρ μ qs e z o B m₀) (hrm : r + 1 ≤ intermediate_field_matrix_condition_8.m) :
    Field.subgroup_growth_condition (G^[11] intermediate_field_matrix_condition_8.m) (fun t : intermediate_field_matrix_condition_8.T => intermediate_field_matrix_condition_8.w t)
      ((Finset.univ.image fun p : Fin intermediate_field_matrix_condition_8.Z.n × marked_index_space r B => intermediate_field_matrix_condition_8.Z.D p.1 (intermediate_field_matrix_condition_8.w p.2)) ∪
        Finset.univ.image fun b' : B => (intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient b'))⁻¹) := by
  classical
  let E : FinitelyIndexedField := { K := intermediate_field_matrix_condition_8.Z.K, τ := intermediate_field_matrix_condition_8.T, y := fun t => intermediate_field_matrix_condition_8.w t, indep := intermediate_field_matrix_condition_8.indep }
  have log_height_le_of_size_bound : ∀ i, Alg_102 (G intermediate_field_matrix_condition_8.m) E.y (intermediate_field_matrix_condition_8.w i) := intermediate_field_matrix_condition_8.size
  have hn := intermediate_field_matrix_condition_8.scale_error_le_fourth_pow
  have h_loc_18716 : ∀ c : ℤ, c.natAbs ≤ 1 → Alg_102 (G^[2] intermediate_field_matrix_condition_8.m) E.y (c : intermediate_field_matrix_condition_8.Z.K) :=
    fun c hc => h_loc_23921.alg_size_arithmetic.power_series_condition_map (log_height_le_of_size_bound marked_index_space.exists_aeval_compatible_specialization) c (hc.trans Nat.one_le_two_pow)
  have hcard : Fintype.card E.τ ≤ G^[2] intermediate_field_matrix_condition_8.m :=
    (intermediate_field_matrix_condition_8.card_parameter_set_le_cube.trans (by omega)).trans (hG.le_iterate_of_growth 2 intermediate_field_matrix_condition_8.m)
  have hD : ∀ j i, Alg_102 (G^[3] intermediate_field_matrix_condition_8.m) E.y (intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w i)) := by
    intro j i
    refine h_loc_23921.derivation_complexity_bound E (G^[2] intermediate_field_matrix_condition_8.m) (intermediate_field_matrix_condition_8.Z.D j) (intermediate_field_matrix_condition_8.w i) ⟨hcard, hcard, fun t => ?_⟩
      ((log_height_le_of_size_bound i).mono
        (show G^[1] intermediate_field_matrix_condition_8.m ≤ G^[2] intermediate_field_matrix_condition_8.m from hG.iterate_le_size_add_mul (by norm_num) le_rfl))
    have h := intermediate_field_matrix_condition_8.dual j (intermediate_field_matrix_condition_8.free.symm t)
    rw [Equiv.apply_symm_apply] at h
    change Alg_102 _ _ (intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w t.1))
    rw [h]
    split_ifs
    · exact_mod_cast h_loc_18716 1 (by simp)
    · exact_mod_cast h_loc_18716 0 (by simp)
  have hinv : ∀ b' : B, Alg_102 (G^[2] intermediate_field_matrix_condition_8.m) E.y (intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient b'))⁻¹ := fun b' =>
    h_loc_23921.alg_size_arithmetic.exi_104 (log_height_le_of_size_bound (marked_index_space.exists_etale_principal_quotient b'))
  refine ⟨?_, fun x hx => ?_⟩
  · have hB : B.card ≤ r + 1 := (Finset.card_le_univ B).trans (by simp)
    calc _ ≤ _ := Finset.card_union_le _ _
      _ ≤ intermediate_field_matrix_condition_8.Z.n * Fintype.card (marked_index_space r B) + B.card := by
          gcongr
          · exact Finset.card_image_le.trans (by simp)
          · exact Finset.card_image_le.trans (by simp)
      _ ≤ intermediate_field_matrix_condition_8.m * (1 + (intermediate_field_matrix_condition_8.m + (intermediate_field_matrix_condition_8.m * intermediate_field_matrix_condition_8.m + (intermediate_field_matrix_condition_8.m * intermediate_field_matrix_condition_8.m + intermediate_field_matrix_condition_8.m)))) + intermediate_field_matrix_condition_8.m := by
          rw [card_marked_index_space]
          gcongr <;> omega
      _ ≤ (intermediate_field_matrix_condition_8.m + 1) ^ 4 := by nlinarith [Nat.zero_le intermediate_field_matrix_condition_8.m]
      _ ≤ G^[3] intermediate_field_matrix_condition_8.m := hG.pow_le_span_bounded_monomials (by have := hG.add_le_iterate_succ_of_le_iterate_2 2 intermediate_field_matrix_condition_8.m; omega)
          ((by norm_num : 4 ≤ 1000).trans (hG.thousand_le_majorant intermediate_field_matrix_condition_8.m))
      _ ≤ G^[11] intermediate_field_matrix_condition_8.m := hG.iterate_le_size_add_mul (by norm_num) le_rfl
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨⟨j, i⟩, -, rfl⟩ := Finset.mem_image.mp hx
    exact (hD j i).mono (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
  · obtain ⟨b', -, rfl⟩ := Finset.mem_image.mp hx
    exact (hinv b').mono (hG.iterate_le_size_add_mul (by norm_num) le_rfl)

open Classical in
private theorem PolynomialSpecializationData.homogeneous_specialization_bound_3 (hG : Num_100 G) {g : ℕ} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : HomogeneousMatrixFamily ρ)
    (h_loc_16318 : ∀ a b l, ∃ Q, Bounded_1 g Q ∧ specialise_1 θ Q = ω.c a b l) (hq : Bounded_1 g qs)
    (hs : (specialise_1 θ qs).IsHomogeneous e) (log_height_le_of_size_bound : aeval z (specialise_1 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (intermediate_field_matrix_condition_8 : PolynomialSpecializationData G θ ρ μ qs e z o B m₀) (hgm : g ≤ intermediate_field_matrix_condition_8.m)
    (hrm : r + 1 ≤ intermediate_field_matrix_condition_8.m) (hn : intermediate_field_matrix_condition_8.Z.n ≤ r) (φ : w_arith.V.FieldValuedPoint intermediate_field_matrix_condition_8.Z.K F) (h_ne_208 : z o ≠ 0)
    (hD : ∀ j i, intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w i) ∈ φ.A) (hinv : ∀ b' : B, (intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient b'))⁻¹ ∈ φ.A)
    (hw : ∀ i, intermediate_field_matrix_condition_8.w i ∈ φ.A ∧ φ.val (intermediate_field_matrix_condition_8.w i) = marked_coordinates θ qs e z o i)
    (v : AbsoluteValue F ℝ) (b : Fin (r + 1)) (hvb : ∀ b', v (z b') ≤ v (z b)) :
    ∃ I : Fin intermediate_field_matrix_condition_8.Z.n → marked_index_space r B, evaluate_indexed_coordinates intermediate_field_matrix_condition_8.Z intermediate_field_matrix_condition_8.w φ I ≠ 0 ∧
      point_absolute_value_condition intermediate_field_matrix_condition_8.Z ω (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e φ v b ≤
        (if IsNonarchimedean v then 1 else (G^[2] intermediate_field_matrix_condition_8.m : ℝ)) *
          max 1 (v (algebraMap k F θ)) ^ (G^[2] intermediate_field_matrix_condition_8.m) * v (evaluate_indexed_coordinates intermediate_field_matrix_condition_8.Z intermediate_field_matrix_condition_8.w φ I) ∧
      (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = b ∧
          (I t = marked_index_space.exists_factor_cyclic_quotient l b' ∨ I t = marked_index_space.shift l b')) ∨
        ∃ b' : B, b'.1 = b ∧ I t = marked_index_space.exists_etale_principal_quotient b') ∧
      (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (intermediate_field_matrix_condition_8.w (I t))) = 1 ∨
        ∃ b' : B, I t = marked_index_space.exists_etale_principal_quotient b' ∧ v (φ.val (intermediate_field_matrix_condition_8.w (I t))) ≤ 1) := by
  have hzb : z b ≠ 0 := fun h =>
    h_ne_208 (v.eq_zero.mp (le_antisymm (by simpa [h] using hvb o) (v.nonneg _)))
  set b' : B := ⟨b, (hB b).2 hzb⟩ with hb'
  have h_mem_1352 : intermediate_field_matrix_condition_8.Z.ξ b ≠ 0 := intermediate_field_matrix_condition_8.coordinate_ne_zero_3 b'
  have h_loc_8883 : ∀ l, φ.val (intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient l b')) = z l / z b := fun l => by
    rw [(hw _).2]
    change (z l / z o) / (z b / z o) = z l / z b
    field_simp
  have h_le_85 : ∀ l, v (z l / z b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hvb l) (v.nonneg _)
  have h_ne_zero_1181 : φ.val (intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient b')) ≠ 0 := by
    have hσ := hs.aeval_smul_of_homogeneous (z o)⁻¹ z
    rw [show (fun i => (z o)⁻¹ * z i) = fun l => z l / z o from funext fun i => by ring] at hσ
    rw [(hw _).2]
    change aeval (fun l => z l / z o) (specialise_1 θ qs) / (z b / z o) ^ e ≠ 0
    rw [hσ]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_ne_208)) log_height_le_of_size_bound)
      (pow_ne_zero _ (div_ne_zero hzb h_ne_208))
  let U : Option (Fin (r + 1)) → marked_index_space r B := fun κ => κ.elim (marked_index_space.exists_etale_principal_quotient b') fun l =>
    if v (z l / z b) = 1 then marked_index_space.exists_factor_cyclic_quotient l b' else marked_index_space.shift l b'
  have hU : ∀ l, (φ.val (intermediate_field_matrix_condition_8.w (U (some l))) ≠ 0 ∧ v (φ.val (intermediate_field_matrix_condition_8.w (U (some l)))) ≤ 2 ∧
      (IsNonarchimedean v → v (φ.val (intermediate_field_matrix_condition_8.w (U (some l)))) = 1)) ∧
      ∀ j, intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w (U (some l))) = intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient l b')) := by
    intro l
    by_cases h : v (z l / z b) = 1
    · simp only [U, Option.elim, h, ↓reduceIte, h_loc_8883]
      exact ⟨⟨fun h0 => by simp [h0] at h, by linarith, fun _ => trivial⟩, fun _ => trivial⟩
    · simp only [U, Option.elim, h, ↓reduceIte, intermediate_field_matrix_condition_8.marked_index_matrix_relation, map_add,
        Derivation.map_one_eq_zero, zero_add]
      have h_loc_20222 : φ.val (1 + intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient l b')) = 1 + z l / z b := by
        have := (place_aeval φ (fun _ : Unit => intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient l b')) (fun _ => (hw _).1)
          (1 + X ())).2
        simpa [h_loc_8883] using this
      rw [h_loc_20222]
      refine ⟨⟨fun h0 => h ?_, ?_, fun wed_100 => le_antisymm ?_ ?_⟩, fun _ => trivial⟩
      · rw [show z l / z b = -1 by linear_combination h0, map_neg_eq_map, map_one]
      · exact (v.add_le 1 _).trans (by rw [map_one]; linarith [h_le_85 l])
      · exact (wed_100 1 _).trans (max_le (map_one v).le (h_le_85 l))
      · have h1 := wed_100 (1 + z l / z b) (-(z l / z b))
        rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h1
        exact (le_max_iff.mp h1).resolve_right (not_le.mpr (lt_of_le_of_ne (h_le_85 l) h))
  let V : Option (Fin (r + 1)) → Fin intermediate_field_matrix_condition_8.Z.n → F := fun κ j =>
    φ.val (intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w (U κ))) / φ.val (intermediate_field_matrix_condition_8.w (U κ))
  have h_ne_zero_517 : ∀ L : Fin intermediate_field_matrix_condition_8.Z.n → Option (Fin (r + 1)),
      evaluate_indexed_coordinates intermediate_field_matrix_condition_8.Z intermediate_field_matrix_condition_8.w φ (U ∘ L) = (Matrix.of fun i j => V (L i) j).det := fun L => by
    rw [evaluate_indexed_coordinates, ← Matrix.det_transpose]
    rfl
  have h_ne_zero_248 : ∀ l j, φ.val (intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient l b'))) =
      φ.val (intermediate_field_matrix_condition_8.w (U (some l))) * V (some l) j := fun l j => by
    simp only [V]
    rw [(hU l).2 j]
    field_simp [(hU l).1.1]
  have h_ne_zero_1072 : ∀ l, intermediate_field_matrix_condition_8.Z.ξ l ∈ φ.A := fun l => intermediate_field_matrix_condition_8.weight_generator_eq l ▸ (hw _).1
  have hex : ∃ L : Fin intermediate_field_matrix_condition_8.Z.n → Option (Fin (r + 1)), evaluate_indexed_coordinates intermediate_field_matrix_condition_8.Z intermediate_field_matrix_condition_8.w φ (U ∘ L) ≠ 0 := by
    have hlt : ∀ t : Fin intermediate_field_matrix_condition_8.Z.n, ∃ l, marked_index_space.exists_geometric_bound_of_generators l = ((intermediate_field_matrix_condition_8.free t : intermediate_field_matrix_condition_8.T) : marked_index_space r B) :=
      fun t => by
        obtain ⟨l, -, hl⟩ := Finset.mem_image.mp (intermediate_field_matrix_condition_8.subset_indices (intermediate_field_matrix_condition_8.free t).2)
        exact ⟨l, hl⟩
    choose lt hlt using hlt
    have hK : ∀ l j, intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.Z.ξ l) = intermediate_field_matrix_condition_8.Z.ξ b * intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient l b')) -
        intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient l b') * intermediate_field_matrix_condition_8.Z.ξ b ^ 2 * intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient o b')) := by
      intro l j
      have h1 := congrArg (intermediate_field_matrix_condition_8.Z.D j) (intermediate_field_matrix_condition_8.coordinate_ratio_mul l b')
      have h2 := congrArg (intermediate_field_matrix_condition_8.Z.D j) (intermediate_field_matrix_condition_8.coordinate_ratio_mul o b')
      have h3 := intermediate_field_matrix_condition_8.coordinate_ratio_mul o b'
      rw [intermediate_field_matrix_condition_8.distinguished_coordinate_eq_one] at h2 h3
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1 h2
      rw [Derivation.map_one_eq_zero] at h2
      linear_combination (-1 : intermediate_field_matrix_condition_8.Z.K) * h1 + (intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient l b') * intermediate_field_matrix_condition_8.Z.ξ b) * h2 -
        (intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient l b') * intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.Z.ξ b)) * h3
    let γ : Fin intermediate_field_matrix_condition_8.Z.n → Option (Fin (r + 1)) → F := fun t κ => κ.elim 0 fun l =>
      φ.val (intermediate_field_matrix_condition_8.w (U (some l))) * ((if l = lt t then φ.val (intermediate_field_matrix_condition_8.Z.ξ b) else 0) -
        if l = o then φ.val (intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient (lt t) b')) * φ.val (intermediate_field_matrix_condition_8.Z.ξ b) ^ 2 else 0)
    have height_bihomogeneous_le : (Matrix.of fun t j => ∑ κ, γ t κ * V κ j) = 1 := by
      ext t j
      rw [Matrix.one_apply, Matrix.of_apply, Fintype.sum_option]
      have com_102 := place_aeval φ ![intermediate_field_matrix_condition_8.Z.ξ b, intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient (lt t) b')),
        intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient (lt t) b'), intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient o b'))]
        (fun i => by fin_cases i <;> simp [h_ne_zero_1072, hD, (hw _).1]) (X 0 * X 1 - X 2 * X 0 ^ 2 * X 3)
      simp only [map_sub, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at com_102
      have hme_109 : intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.Z.ξ (lt t)) = if j = t then 1 else 0 := by
        rw [← intermediate_field_matrix_condition_8.weight_generator_eq, hlt t]
        exact intermediate_field_matrix_condition_8.dual j t
      rw [← hK, hme_109] at com_102
      have hsum : ∑ l, γ t (some l) * V (some l) j = φ.val (intermediate_field_matrix_condition_8.Z.ξ b) *
          φ.val (intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient (lt t) b'))) -
          φ.val (intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient (lt t) b')) * φ.val (intermediate_field_matrix_condition_8.Z.ξ b) ^ 2 *
            φ.val (intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient o b'))) := by
        have hl : ∀ l, γ t (some l) * V (some l) j =
            ((if l = lt t then φ.val (intermediate_field_matrix_condition_8.Z.ξ b) else 0) -
              if l = o then φ.val (intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient (lt t) b')) * φ.val (intermediate_field_matrix_condition_8.Z.ξ b) ^ 2
              else 0) * φ.val (intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient l b'))) := fun l => by
          simp only [γ, Option.elim]
          rw [h_ne_zero_248]
          ring
        simp only [hl, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      rw [hsum, ← com_102.2]
      simp only [γ, Option.elim, zero_mul, zero_add]
      by_cases h : t = j
      · simp [h, φ.val_100]
      · simp [h, Ne.symm h, φ.place_val_zero]
    have dif_105 := congrArg Matrix.det height_bihomogeneous_le
    rw [det_row_sum_expand, Matrix.det_one] at dif_105
    obtain ⟨L, -, hL⟩ := Finset.exists_ne_zero_of_sum_ne_zero (dif_105 ▸ one_ne_zero)
    exact ⟨L, (h_ne_zero_517 L).symm ▸ right_ne_zero_of_mul hL⟩
  obtain ⟨L₀, h_lt_952⟩ := Finite.exists_max fun L : Fin intermediate_field_matrix_condition_8.Z.n → Option (Fin (r + 1)) =>
    v (evaluate_indexed_coordinates intermediate_field_matrix_condition_8.Z intermediate_field_matrix_condition_8.w φ (U ∘ L))
  have hmax : ∀ L : Fin intermediate_field_matrix_condition_8.Z.n → Option (Fin (r + 1)),
      v (Matrix.of fun i j => V (L i) j).det ≤ v (evaluate_indexed_coordinates intermediate_field_matrix_condition_8.Z intermediate_field_matrix_condition_8.w φ (U ∘ L₀)) :=
    fun L => h_ne_zero_517 L ▸ h_lt_952 L
  have eva_108 : evaluate_indexed_coordinates intermediate_field_matrix_condition_8.Z intermediate_field_matrix_condition_8.w φ (U ∘ L₀) ≠ 0 := fun h0 => by
    obtain ⟨L, hL⟩ := hex
    have := h_lt_952 L
    rw [h0, map_zero] at this
    exact hL (v.eq_zero.mp (le_antisymm this (v.nonneg _)))
  choose integral_transform_congruence h_arg_9735 one_sub_commutes_ad using h_loc_16318
  set N := max 1 (v (algebraMap k F θ)) with hN
  have hN1 : 1 ≤ N := le_max_left _ _
  let h_loc_17800 : Option (Fin (r + 1)) → marked_index_space r B := fun o' =>
    o'.elim marked_index_space.exists_aeval_compatible_specialization fun l => marked_index_space.exists_factor_cyclic_quotient l b'
  let coef : Fin ω.g → Fin (r + 1) → intermediate_field_matrix_condition_8.Z.K := fun a l =>
    aeval (fun o' => intermediate_field_matrix_condition_8.w (h_loc_17800 o')) (integral_transform_congruence a b l)
  have h_loc_11889 : ∀ l, intermediate_field_matrix_condition_8.Z.ξ l / intermediate_field_matrix_condition_8.Z.ξ b = intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient l b') := fun l =>
    (eq_div_of_mul_eq h_mem_1352 (intermediate_field_matrix_condition_8.coordinate_ratio_mul l b')).symm
  have h_loc_16179 : ∀ a l, aeval (fun l' => intermediate_field_matrix_condition_8.Z.ξ l' / intermediate_field_matrix_condition_8.Z.ξ b) (ω.c a b l) = coef a l :=
    fun a l => by
      rw [← one_sub_commutes_ad, aeval_specialise]
      congr 2
      funext o'
      cases o' with
      | none => exact intermediate_field_matrix_condition_8.specialization_eq_algebra_map.symm
      | some l' => exact h_loc_11889 l'
  have h_le_1258 : ∀ a l, coef a l ∈ φ.A ∧ v (φ.val (coef a l)) ≤ 2 ^ g * N ^ g ∧
      (IsNonarchimedean v → v (φ.val (coef a l)) ≤ N ^ g) := fun a l => by
    obtain ⟨hm, wed_100⟩ := place_aeval φ (fun o' => intermediate_field_matrix_condition_8.w (h_loc_17800 o')) (fun o' => (hw _).1) (integral_transform_congruence a b l)
    refine ⟨hm, ?_⟩
    rw [wed_100]
    refine valuation_aeval_bound_2 v (h_arg_9735 a b l) _ hN1 fun o' => ?_
    cases o' with
    | none => exact (congrArg v ((hw _).2)).le.trans (le_max_right _ _)
    | some l' => exact (congrArg v (h_loc_8883 l')).le.trans ((h_le_85 l').trans hN1)
  let β : Fin ω.g → Option (Fin (r + 1)) → F := fun a κ => κ.elim 0 fun l =>
    φ.val (coef a l) * φ.val (intermediate_field_matrix_condition_8.w (U (some l)))
  let A : ℝ := (if IsNonarchimedean v then 1 else 2 ^ (g + 1)) * N ^ g
  have hA1 : 1 ≤ A := by
    simp only [A]
    split_ifs
    · simpa using one_le_pow₀ hN1
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hN1)
  have hβ : ∀ a κ, v (β a κ) ≤ A := fun a κ => by
    cases κ with
    | none => simpa [β] using zero_le_one.trans hA1
    | some l =>
      simp only [β, Option.elim, map_mul, A]
      have hc := h_le_1258 a l
      have hu := (hU l).1
      split_ifs with wed_100
      · rw [hu.2.2 wed_100, mul_one, one_mul]
        exact hc.2.2 wed_100
      · calc v (φ.val (coef a l)) * v (φ.val (intermediate_field_matrix_condition_8.w (U (some l)))) ≤ (2 ^ g * N ^ g) * 2 :=
            mul_le_mul hc.2.1 hu.2.1 (v.nonneg _) (by positivity)
          _ = 2 ^ (g + 1) * N ^ g := by ring
  have hW : ∀ a j, extension_coordinates intermediate_field_matrix_condition_8.Z ω a j ∈ φ.A ∧
      φ.val (extension_coordinates intermediate_field_matrix_condition_8.Z ω a j) = ∑ κ, β a κ * V κ j := by
    intro a j
    have complex_function_pairing : extension_coordinates intermediate_field_matrix_condition_8.Z ω a j =
        ∑ l, coef a l * intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient l b')) := by
      simp only [extension_coordinates]
      rw [intermediate_field_matrix_condition_8.Z.homogeneous_relation_derivation_identity hρ ω intermediate_field_matrix_condition_8.eqns a b h_mem_1352 (intermediate_field_matrix_condition_8.Z.D j)]
      exact Finset.sum_congr rfl fun l _ => by rw [h_loc_16179, h_loc_11889]
    rw [complex_function_pairing]
    obtain ⟨h1, h2⟩ := place_val_linear_combination φ Finset.univ _ fun l => φ.A.mul_mem (h_le_1258 a l).1 (hD j _)
    refine ⟨h1, h2.trans ?_⟩
    rw [Fintype.sum_option]
    simp only [β, Option.elim, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [φ.residue_congr_mul (h_le_1258 a l).1 (hD j _), h_ne_zero_248]
    ring
  have hs' : aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs) / intermediate_field_matrix_condition_8.Z.ξ b ^ e = intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient b') := by
    rw [← intermediate_field_matrix_condition_8.coordinate_pow_eq_specialization b']
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ h_mem_1352)
  have h_loc_12267 : intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient b') ≠ 0 := fun h => h_ne_zero_1181 (by rw [h, φ.place_val_zero])
  have hS : ∀ j, intermediate_field_matrix_condition_8.Z.coordinate_power_vector (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e b j ∈ φ.A ∧
      φ.val (intermediate_field_matrix_condition_8.Z.coordinate_power_vector (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e b j) = V none j := by
    intro j
    simp only [PointedFieldExtension.coordinate_power_vector, PointedFieldExtension.prime_factors_at_chart, hs', Pi.smul_apply, smul_eq_mul]
    refine ⟨φ.A.mul_mem (hinv b') (hD j _), (φ.residue_congr_mul (hinv b') (hD j _)).trans ?_⟩
    have hi := φ.residue_congr_mul (hinv b') (hw (marked_index_space.exists_etale_principal_quotient b')).1
    rw [inv_mul_cancel₀ h_loc_12267, φ.val_100] at hi
    simp only [V, U, Option.elim]
    rw [eq_inv_of_mul_eq_one_left hi.symm, div_eq_inv_mul]
  have hbound : ∀ α : Fin intermediate_field_matrix_condition_8.Z.n → Option (Fin (r + 1)) → F, (∀ i κ, v (α i κ) ≤ A) →
      v (Matrix.of fun i j => ∑ κ, α i κ * V κ j).det ≤
        (if IsNonarchimedean v then 1 else (G^[2] intermediate_field_matrix_condition_8.m : ℝ)) *
          N ^ (G^[2] intermediate_field_matrix_condition_8.m) * v (evaluate_indexed_coordinates intermediate_field_matrix_condition_8.Z intermediate_field_matrix_condition_8.w φ (U ∘ L₀)) := by
    intro α hα
    have h := absolute_value_sum_of_products_bound v α V (zero_le_one.trans hA1) hα (v.nonneg _) hmax
    obtain ⟨hc1, nor_101⟩ := pow_and_mul_le_iterate hG (g := g) hrm hgm hn
    have ten_101 : (N ^ g) ^ intermediate_field_matrix_condition_8.Z.n ≤ N ^ (G^[2] intermediate_field_matrix_condition_8.m) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hN1 nor_101
    have first_period_eq := v.nonneg (evaluate_indexed_coordinates intermediate_field_matrix_condition_8.Z intermediate_field_matrix_condition_8.w φ (U ∘ L₀))
    simp only [A] at h
    split_ifs at h ⊢ with wed_100
    · refine (h.2 wed_100).trans ?_
      rw [one_mul, one_mul]
      exact mul_le_mul_of_nonneg_right ten_101 first_period_eq
    · refine h.1.trans ?_
      rw [Fintype.card_option, Fintype.card_fin, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ten_101 (by positivity) (by positivity)) first_period_eq
      exact_mod_cast hc1
  refine ⟨U ∘ L₀, eva_108, ?_, ?_, ?_⟩
  · refine Real.iSup_le (fun f => ?_) (by positivity)
    obtain ⟨f, hf⟩ := f
    simp only [PointedFieldExtension.coordinate_value_finset, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hf
    rcases hf with ⟨I, rfl⟩ | ⟨⟨J, i₀⟩, rfl⟩
    · change v (φ.val (Matrix.of fun i => extension_coordinates intermediate_field_matrix_condition_8.Z ω (I i)).det) ≤ _
      rw [(det_mem_and_map_1 φ (Matrix.of fun i => extension_coordinates intermediate_field_matrix_condition_8.Z ω (I i)) fun i j => (hW _ _).1).2]
      have hM : (Matrix.of fun i j => φ.val ((Matrix.of fun i => extension_coordinates intermediate_field_matrix_condition_8.Z ω (I i)) i j)) =
          Matrix.of fun i j => ∑ κ, β (I i) κ * V κ j := by
        ext i j
        exact (hW _ _).2
      rw [hM]
      exact hbound _ fun i κ => hβ _ _
    · let α : Fin intermediate_field_matrix_condition_8.Z.n → Option (Fin (r + 1)) → F := fun i κ =>
        if i = i₀ then κ.elim 1 fun _ => 0 else β (J i) κ
      have hmem : ∀ i j, Matrix.updateRow (Matrix.of fun i => extension_coordinates intermediate_field_matrix_condition_8.Z ω (J i)) i₀
          (intermediate_field_matrix_condition_8.Z.coordinate_power_vector (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e b) i j ∈ φ.A := by
        intro i j
        rw [Matrix.updateRow_apply]
        split_ifs
        exacts [(hS j).1, (hW _ _).1]
      change v (φ.val (Matrix.updateRow (Matrix.of fun i => extension_coordinates intermediate_field_matrix_condition_8.Z ω (J i)) i₀
        (intermediate_field_matrix_condition_8.Z.coordinate_power_vector (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e b)).det) ≤ _
      rw [(det_mem_and_map_1 φ _ hmem).2]
      have hM : (Matrix.of fun i j => φ.val (Matrix.updateRow
          (Matrix.of fun i => extension_coordinates intermediate_field_matrix_condition_8.Z ω (J i)) i₀
          (intermediate_field_matrix_condition_8.Z.coordinate_power_vector (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e b) i j)) =
          Matrix.of fun i j => ∑ κ, α i κ * V κ j := by
        ext i j
        simp only [Matrix.of_apply, Matrix.updateRow_apply, α]
        split_ifs
        · rw [(hS j).2, Fintype.sum_option]
          simp
        · exact (hW _ _).2
      rw [hM]
      refine hbound α fun i κ => ?_
      simp only [α]
      split_ifs
      · cases κ with
        | none => simpa using hA1
        | some l => simpa using zero_le_one.trans hA1
      · exact hβ _ _
  · intro t
    cases h : L₀ t with
    | none => exact Or.inr ⟨b', rfl, by simp [U, h]⟩
    | some l =>
      refine Or.inl ⟨l, b', rfl, ?_⟩
      simp only [Function.comp_apply, h, U, Option.elim]
      split_ifs
      exacts [Or.inl rfl, Or.inr rfl]
  · intro wed_100 hθ t
    cases h : L₀ t with
    | none =>
      refine Or.inr ⟨b', by simp [U, h], ?_⟩
      simp only [Function.comp_apply, h, U, Option.elim]
      have hσ := hs.aeval_smul_of_homogeneous (z b / z o) fun l => z l / z b
      rw [show (fun i => z b / z o * (z i / z b)) = fun l => z l / z o from
        funext fun i => by field_simp] at hσ
      rw [(hw _).2]
      change v (aeval (fun l => z l / z o) (specialise_1 θ qs) / (z b / z o) ^ e) ≤ 1
      rw [hσ, mul_div_cancel_left₀ _ (pow_ne_zero _ (div_ne_zero hzb h_ne_208)), aeval_specialise]
      refine ((valuation_aeval_bound_2 v hq _ le_rfl fun o' => ?_).2 wed_100).trans (by simp)
      cases o' with
      | none => exact hθ
      | some l => exact h_le_85 l
    | some l =>
      left
      simp only [Function.comp_apply, h]
      exact (hU l).1.2.2 wed_100

end PolynomialSpecializationData

variable {r : ℕ} {B : Finset (Fin (r + 1))}

open Classical in
theorem homogeneous_family_size_bound {G : ℕ → ℕ} (hG : Num_100 G) (h_loc_23921 : Pol_100.EquivariantRadialContraction G) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k}
    {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : HomogeneousMatrixFamily ρ) (hlo_122 : effective_coset_condition_1 g θ ρ ω)
    {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} (hq : Bounded_1 g qs) {e : ℕ}
    (hs : (specialise_1 θ qs).IsHomogeneous e) {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} (log_height_le_of_size_bound : aeval z (specialise_1 θ qs) ≠ 0) {o : Fin (r + 1)}
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀)
    (intermediate_field_matrix_condition_8 : PolynomialSpecializationData G θ ρ μ qs e z o B m₀) :
    ∃ 𝒢 : Finset intermediate_field_matrix_condition_8.Z.K, Field.subgroup_growth_condition (G^[11] intermediate_field_matrix_condition_8.m) (fun t : intermediate_field_matrix_condition_8.T => intermediate_field_matrix_condition_8.w t) 𝒢 ∧
      (∀ j i, intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w i) ∈ 𝒢) ∧
      ∀ φ : w_arith.V.FieldValuedPoint intermediate_field_matrix_condition_8.Z.K F, intermediate_field_matrix_condition_8.Z.field_valued_point_coordinate_condition 𝒢 z φ →
      (∀ i, intermediate_field_matrix_condition_8.w i ∈ φ.A ∧ φ.val (intermediate_field_matrix_condition_8.w i) = marked_coordinates θ qs e z o i) →
        ∀ (v : AbsoluteValue F ℝ) (b : Fin (r + 1)), (∀ b', v (z b') ≤ v (z b)) →
          ∃ I : Fin intermediate_field_matrix_condition_8.Z.n → marked_index_space r B, evaluate_indexed_coordinates intermediate_field_matrix_condition_8.Z intermediate_field_matrix_condition_8.w φ I ≠ 0 ∧
            point_absolute_value_condition intermediate_field_matrix_condition_8.Z ω (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e φ v b ≤
              (if IsNonarchimedean v then 1 else (G^[2] intermediate_field_matrix_condition_8.m : ℝ)) *
                max 1 (v (algebraMap k F θ)) ^ (G^[2] intermediate_field_matrix_condition_8.m) * v (evaluate_indexed_coordinates intermediate_field_matrix_condition_8.Z intermediate_field_matrix_condition_8.w φ I) ∧
            (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = b ∧
                (I t = marked_index_space.exists_factor_cyclic_quotient l b' ∨ I t = marked_index_space.shift l b')) ∨
              ∃ b' : B, b'.1 = b ∧ I t = marked_index_space.exists_etale_principal_quotient b') ∧
            (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (intermediate_field_matrix_condition_8.w (I t))) = 1 ∨
              ∃ b' : B, I t = marked_index_space.exists_etale_principal_quotient b' ∧ v (φ.val (intermediate_field_matrix_condition_8.w (I t))) ≤ 1) := by
  classical
  have hgm : g ≤ intermediate_field_matrix_condition_8.m := ((hG.weight_lt_of_boundary_bound g).le.trans hm₀).trans intermediate_field_matrix_condition_8.index_and_power_bounds
  have hrm : r + 1 ≤ intermediate_field_matrix_condition_8.m := hlo_122.succ_rank_le_genus.trans hgm
  have hD : ∀ j i, intermediate_field_matrix_condition_8.Z.D j (intermediate_field_matrix_condition_8.w i) ∈ (Finset.univ.image fun p : Fin intermediate_field_matrix_condition_8.Z.n × marked_index_space r B =>
      intermediate_field_matrix_condition_8.Z.D p.1 (intermediate_field_matrix_condition_8.w p.2)) ∪ Finset.univ.image fun b' : B => (intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient b'))⁻¹ :=
    fun j i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i)))
  refine ⟨_, intermediate_field_matrix_condition_8.matrix_size_bound_15 hG h_loc_23921 hrm, hD, fun φ h_loc_14065 hw v b hvb => ?_⟩
  exact intermediate_field_matrix_condition_8.homogeneous_specialization_bound_3 hG hρ ω hlo_122.exists_bounded_coeff_lift hq hs log_height_le_of_size_bound hB hgm hrm intermediate_field_matrix_condition_8.scale_error_le_fourth_pow φ (intermediate_field_matrix_condition_8.order_eq_of_normalized ▸ h_loc_14065.1)
    (fun j i => h_loc_14065.2.1 _ (hD j i))
    (fun b' => h_loc_14065.2.1 _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b'))))
    hw v b hvb

end EffectiveForm_1

end Corollaries_1.GeneratedCotangent_1
