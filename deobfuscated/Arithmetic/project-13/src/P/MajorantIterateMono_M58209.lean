import P.EvalWeightedHomogeneousScale_M33132
import P.RadicalMapMaximalIdealOfReducedFibers_M83655
import P.ExistsSiegelCombinationMatrix_M16263

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.AllDegreesForm_1 w_arith.RelativeForm_1
open AbcStatement_1 (ht)

namespace is_absolutely_irreducible

theorem monotone_power_growth_zero : Monotone (power_growth_bound 0) := fun a b h => by
  unfold power_growth_bound
  exact Nat.pow_le_pow_left (by omega) _

theorem self_le_power_growth (b : ℕ) : b ≤ power_growth_bound 0 b := by
  unfold power_growth_bound
  exact le_trans (by omega) (Nat.le_self_pow (by norm_num) (0 + b + 2))

theorem maj_100 {i j : ℕ} (b : ℕ) (h : i ≤ j) : (power_growth_bound 0)^[i] b ≤ (power_growth_bound 0)^[j] b :=
  Monotone.monotone_iterate_of_le_map monotone_power_growth_zero (self_le_power_growth b) h

theorem successor_cube_le_power_growth (g : ℕ) : (g + 1) ^ 3 ≤ power_growth_bound 0 g := by
  unfold power_growth_bound
  calc (g + 1) ^ 3 ≤ (0 + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (0 + g + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem cubic_input_le_iterated_growth (g : ℕ) : hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) ≤ (power_growth_bound 0)^[10] g := by
  unfold hom_congruence_of_trace_nondegenerate
  rw [show (9 : ℕ) ^ 1 = 9 by norm_num, Function.iterate_succ_apply]
  exact monotone_power_growth_zero.iterate 9 (successor_cube_le_power_growth g)

theorem nested_product_le_power_growth (X : ℕ) : X * (X * (X * (X + 1) + 1) + 2) ≤ power_growth_bound 0 X := by
  unfold power_growth_bound
  calc X * (X * (X * (X + 1) + 1) + 2) ≤ (0 + X + 2) ^ 4 := by ring_nf; nlinarith [Nat.zero_le X]
    _ ≤ (0 + X + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem nested_growth_le_next_bound {k N g : ℕ} (hk : k ≤ g) (hN : N ≤ g) :
    k * (N * (hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2) ≤ hom_congruence_of_trace_nondegenerate 0 2 g := by
  set X := (power_growth_bound 0)^[10] g with hX
  have h_le_6348 : g ≤ X := maj_100 (i := 0) g (Nat.zero_le 10)
  have h₁ : hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) ≤ X := cubic_input_le_iterated_growth g
  calc k * (N * (hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2)
      ≤ X * (X * (X * (X + 1) + 1) + 2) := by gcongr <;> omega
    _ ≤ power_growth_bound 0 X := nested_product_le_power_growth X
    _ = (power_growth_bound 0)^[11] g := (Function.iterate_succ_apply' _ _ _).symm
    _ ≤ hom_congruence_of_trace_nondegenerate 0 2 g := maj_100 g (by norm_num)

theorem finite_place_apply_integer_le_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (t : 𝓞 F) :
    w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t

theorem absolute_value_le_exp_log_height {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (t : 𝓞 F) : w (t : F) ≤ Real.exp (translated_modular_norm.lie_hom_of_commutator t) := by
  unfold translated_modular_norm.lie_hom_of_commutator
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← InfinitePlace.norm_embedding_eq]
  exact le_trans (norm_embedding_le_house _ _) (le_max_right _ _)

theorem height_div_le_2 {F : Type} [Field F] [NumberField F] (a b : F) : ht (a / b) ≤ ht a + ht b := by
  unfold AbcStatement_1.ht
  rw [← add_div, div_eq_mul_inv a b]
  gcongr
  exact le_trans (Height.logHeight₁_mul_le _ _) (by rw [Height.logHeight₁_inv])

theorem logarithmic_field_height_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logarithmic_field_height F := by
  unfold logarithmic_field_height
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hR : 0 ≤ log_discriminant F := by
    unfold log_discriminant
    exact div_nonneg (Real.log_nonneg hD) (by positivity)
  linarith [Real.log_nonneg hd]

theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a := by
  unfold AbcStatement_1.ht
  exact div_nonneg (Height.zero_le_logHeight₁ a) (Nat.cast_nonneg _)

end is_absolutely_irreducible

open is_absolutely_irreducible in
theorem absolute_irreducibility : is_absolutely_irreducible := by
  intro _ h_arg_791 har_101 F _ _ k s r g 𝓛 c x V A J hk hs h_lt_130 hsr _ hV blo_104 h_loc_18716
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  apply h_loc_18716
  have ultrafilter_prime_weight : (k : ℝ) * (((s + r : ℕ) : ℝ) * ((hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) : ℕ) * ((s + r : ℕ) + 1) + 1)
      + 2) ≤ (hom_congruence_of_trace_nondegenerate 0 2 g : ℕ) := by exact_mod_cast nested_growth_le_next_bound h_lt_130 hsr
  have h_lt_1250 : 0 < ((hom_congruence_of_trace_nondegenerate 0 2 g : ℕ) : ℝ) := by
    have h₁ : 0 < power_growth_bound 0 g := by unfold power_growth_bound; positivity
    exact_mod_cast lt_of_lt_of_le h₁ (maj_100 (i := 1) g (by norm_num : 1 ≤ 9 ^ 2))
  set G : ℝ := ((hom_congruence_of_trace_nondegenerate 0 2 g : ℕ) : ℝ) with h_loc_7129
  set G₁ : ℝ := ((hom_congruence_of_trace_nondegenerate 0 1 ((g + 1) ^ 3) : ℕ) : ℝ) with h_arg_13892
  set N : ℝ := ((s + r : ℕ) : ℝ) with h_loc_22791
  have hG₁ : 0 ≤ G₁ := Nat.cast_nonneg _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  clear_value G G₁ N
  have hfe := logarithmic_field_height_nonneg F
  have h_loc_6867 : 1 ≤ height_1 c := by
    unfold height_1
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ht_nonneg_of_number_field (c k)]
  rw [mul_add] at blo_104
  have h_le_8006 : G * height_1 c ≤ J := by nlinarith
  have h_le_448 : G * logarithmic_field_height F ≤ J := by nlinarith
  have h_loc_16021 : 0 ≤ J := by nlinarith
  have hS : G * ∑ l, ht (x l) ≤ N * J := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (x l) ≤ ∑ _l : Fin s ⊕ Fin r, J := Finset.sum_le_sum fun l _ => (hcon l).le
      _ = N * J := by simp [h_loc_22791]
  let i₀ : Fin s := ⟨0, hs⟩
  have hVl : ∀ l, ht (V i₀ l) ≤ G₁ * (height_1 c + ∑ l, ht (x l)) := by
    intro l
    have h := har_101 ((g + 1) ^ 3) F (𝓛.γ ⊕ (Fin s ⊕ Fin r)) (Sum.elim c x) (V i₀ l) (hV i₀ l)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [← h_arg_13892] at h
    calc ht (V i₀ l) ≤ _ := h
      _ = G₁ * (height_1 c + ∑ l, ht (x l)) := by unfold height_1; ring
  have uniform_points_of_field_descent : ∀ l, G * ht (V i₀ l / x l) ≤ (G₁ * (N + 1) + 1) * J := by
    intro l
    have h₁ := height_div_le_2 (V i₀ l) (x l)
    have h₂ := hVl l
    have h₃ := (hcon l).le
    calc G * ht (V i₀ l / x l) ≤ G * (G₁ * (height_1 c + ∑ l, ht (x l)) + ht (x l)) := by
          gcongr; linarith
      _ = G₁ * (G * height_1 c + G * ∑ l, ht (x l)) + G * ht (x l) := by ring
      _ ≤ G₁ * (J + N * J) + J := by gcongr
      _ = (G₁ * (N + 1) + 1) * J := by ring
  have hsum : G * ∑ l, ht (V i₀ l / x l) ≤ N * ((G₁ * (N + 1) + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (V i₀ l / x l) ≤ ∑ _l : Fin s ⊕ Fin r, (G₁ * (N + 1) + 1) * J :=
          Finset.sum_le_sum fun l _ => uniform_points_of_field_descent l
      _ = N * ((G₁ * (N + 1) + 1) * J) := by simp [h_loc_22791]
  have hB : (k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * logarithmic_field_height F) ≤ J := by
    have h_le_2615 : G * (∑ l, ht (V i₀ l / x l) + 2 * logarithmic_field_height F) ≤
        (N * (G₁ * (N + 1) + 1) + 2) * J := by
      calc G * (∑ l, ht (V i₀ l / x l) + 2 * logarithmic_field_height F)
          = G * ∑ l, ht (V i₀ l / x l) + 2 * (G * logarithmic_field_height F) := by ring
        _ ≤ N * ((G₁ * (N + 1) + 1) * J) + 2 * J := by gcongr
        _ = (N * (G₁ * (N + 1) + 1) + 2) * J := by ring
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    refine le_of_mul_le_mul_left ?_ h_lt_1250
    calc G * ((k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * logarithmic_field_height F))
        = k * (G * (∑ l, ht (V i₀ l / x l) + 2 * logarithmic_field_height F)) := by ring
      _ ≤ k * ((N * (G₁ * (N + 1) + 1) + 2) * J) := by gcongr
      _ = (k * (N * (G₁ * (N + 1) + 1) + 2)) * J := by ring
      _ ≤ G * J := by gcongr
  have h_le_3745 : ∑ l, ht (V i₀ l / x l) + 2 * logarithmic_field_height F ≤ J / k := by
    rw [le_div_iff₀ (by exact_mod_cast hk), mul_comm]
    exact hB
  obtain ⟨m, y, hm0, -, hy⟩ := h_arg_791 F (Fin s ⊕ Fin r) Finset.univ fun l => V i₀ l / x l
  have h_loc_18213 : ∀ l, Matrix.vecMul (Pi.single i₀ (m : F)) V l / x l = (y l : F) := by
    intro l
    rw [Matrix.single_vecMul, (hy l (Finset.mem_univ _)).1]
    simp [Matrix.row, mul_div_assoc]
  refine ⟨Pi.single i₀ (m : F), ?_, ?_, ?_⟩
  · intro h
    apply hm0
    have h' := congr_fun h i₀
    simpa using h'
  · intro w
    refine ⟨0, by simp, fun l => ?_⟩
    rw [h_loc_18213, zero_mul, sub_zero]
    exact finite_place_apply_integer_le_one w _
  · intro w l
    rw [h_loc_18213]
    exact le_trans (absolute_value_le_exp_log_height w _)
      (Real.exp_le_exp.mpr (le_trans (hy l (Finset.mem_univ _)).2 h_le_3745))

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1 w_arith.RelativeForm_1
open AbcStatement_1 (ht)

private theorem ht_nonneg_of_number_field {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem lie_word_height_nonneg {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ height_1 c := by
  unfold height_1
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg_of_number_field (c j)]

private theorem log_discriminant_nonneg_3 (K : Type) [Field K] [NumberField K] : 0 ≤ log_discriminant K := by
  unfold log_discriminant
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

private theorem logarithmic_field_height_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ logarithmic_field_height K := by
  unfold logarithmic_field_height
  linarith [Real.log_natCast_nonneg (finrank ℚ K), log_discriminant_nonneg_3 K]

private theorem self_le_succ_pow (n : ℕ) : n ≤ (n + 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.le_succ n).trans (Nat.le_self_pow hn.ne' (n + 1))

private theorem linear_factor_le_height_bound (k K s y : ℕ) :
    k ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
  have hX : 0 < 20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
    have := (s + 2).factorial_pos
    positivity
  calc k = k * 1 := (mul_one k).symm
    _ ≤ k * (20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1)))) :=
        Nat.mul_le_mul_left k hX
    _ = 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by ring

theorem multivariate_height_estimate : multivariate_height_bound := by
  intro F _ _ K k s r W T y g γ _ c J _ _ hK h_loc_15266 hKW hT h_le_8422 blo_104
  refine ⟨(linear_factor_le_height_bound k K s y).trans (hT.trans (h_loc_15266.trans h_le_8422)),
    hK.trans ((self_le_succ_pow K).trans (hKW.trans h_le_8422)), ?_⟩
  exact (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (lie_word_height_nonneg c) (logarithmic_field_height_nonneg F))).trans blo_104

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open Matrix

namespace is_algebraic_set
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem weighted_transpose_factorization (d : NumberFieldBoundParameters F s r) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (hx : ∀ l, d.x l ≠ 0) (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0)
    {C : Matrix (Fin s) (Fin s) F} (hC : C.det ≠ 0) (hν : d.ν = weighted_transpose d.x V * C) :
    ((d.valuation_comparison_of_linear_forms finSumFinEquiv.symm s).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
  have h_loc_3813 : ((d.valuation_comparison_of_linear_forms finSumFinEquiv.symm s).submatrix finSumFinEquiv.symm id).submatrix
      finSumFinEquiv finSumFinEquiv = fromBlocks (diagonal (fun i => (d.x (.inl i))⁻¹) * C) 0
        (d.ν.submatrix Sum.inr id) 1 := by
    ext (a | m) (k | m')
    · simp [NumberFieldBoundParameters.valuation_comparison_of_linear_forms, hν, weighted_transpose, Matrix.mul_apply, hV, diagonal_apply, div_eq_inv_mul]
    · simp [NumberFieldBoundParameters.valuation_comparison_of_linear_forms]
    · simp [NumberFieldBoundParameters.valuation_comparison_of_linear_forms]
    · simp [NumberFieldBoundParameters.valuation_comparison_of_linear_forms, one_apply]
  rw [← det_submatrix_equiv_self finSumFinEquiv, h_loc_3813, det_fromBlocks_zero₁₂, det_one, mul_one,
    det_mul, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hx _)) hC

theorem exists_block_index_map (d : NumberFieldBoundParameters F s r) {j : ℕ} (hj : j < s)
    {π : Fin (s + r) → Fin s ⊕ Fin r}
    (hπ : ((d.valuation_comparison_of_linear_forms π (j + 1)).submatrix finSumFinEquiv.symm id).det ≠ 0) :
    ∃ π' : Fin (s + r) → Fin s ⊕ Fin r,
      ((d.valuation_comparison_of_linear_forms π' j).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
  set A := (d.valuation_comparison_of_linear_forms π (j + 1)).submatrix finSumFinEquiv.symm id with hA
  set k : Fin (s + r) := ⟨j, by omega⟩ with hk
  obtain ⟨i, hi⟩ : ∃ i, A.adjugate k i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h0 : A.adjugate.det = 0 := det_eq_zero_of_row_eq_zero k h
    rw [det_adjugate] at h0
    exact hπ (pow_eq_zero_iff'.mp h0).1
  refine ⟨Function.update π k (finSumFinEquiv.symm i), ?_⟩
  have hcol : (d.valuation_comparison_of_linear_forms (Function.update π k (finSumFinEquiv.symm i)) j).submatrix
      finSumFinEquiv.symm id = A.updateCol k (Pi.single i 1) := by
    ext a c
    by_cases hc : c = k
    · subst hc
      simp [hk, NumberFieldBoundParameters.valuation_comparison_of_linear_forms, Pi.single_apply]
    · have hiff : ((c : ℕ) < j ∧ (c : ℕ) < s) ↔ ((c : ℕ) < j + 1 ∧ (c : ℕ) < s) := by
        have : (c : ℕ) ≠ j := fun h => hc (Fin.ext h)
        omega
      simp only [hA, submatrix_apply, NumberFieldBoundParameters.valuation_comparison_of_linear_forms, updateCol_ne hc,
        Function.update_of_ne hc, id, hiff]
  rw [hcol, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single_one]
  simpa using hi

end is_algebraic_set

open is_algebraic_set in
theorem algebraic_set_property : is_algebraic_set := by
  intro F _ _ s r d V hx hV ⟨C, hC, hν⟩
  have key : ∀ t ≤ s, ∃ π : Fin (s + r) → Fin s ⊕ Fin r,
      ((d.valuation_comparison_of_linear_forms π (s - t)).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨_, by simpa using weighted_transpose_factorization d V hx hV hC hν⟩
    | succ t ih =>
      intro ht
      obtain ⟨π, hπ⟩ := ih (by omega)
      rw [show s - t = s - (t + 1) + 1 by omega] at hπ
      exact exists_block_index_map d (by omega) hπ
  choose π hπ using key
  refine ⟨fun j => if h : j ≤ s then π (s - j) (Nat.sub_le s j) else finSumFinEquiv.symm,
    fun j => ?_⟩
  have hj : (j : ℕ) ≤ s := Nat.lt_succ_iff.mp j.isLt
  simp only [hj, ↓reduceDIte]
  have h := hπ (s - j) (Nat.sub_le s j)
  rwa [Nat.sub_sub_self hj] at h

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField w_arith.RelativeForm_1 w_arith.RelativeForm_1.polynomial_height_condition_37

namespace finite_place_coordinate_bound
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

def weighted_coordinate_matrix (i₀ : ι) (e : ι → ℤ) (u : F) : Matrix ι ι F :=
  Matrix.updateCol 1 i₀ fun l => if l = i₀ then u / e i₀ else -(e l : F) / e i₀

theorem update_col_one_mul_vec (i₀ : ι) (a t : ι → F) (l : ι) :
    (Matrix.updateCol (1 : Matrix ι ι F) i₀ a).mulVec t l =
        (if l = i₀ then 0 else t l) + a l * t i₀ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.updateCol_apply, Matrix.one_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    Finset.sum_congr rfl (g := fun k => if l = k then t k else 0) fun k hk => by
      simp [Finset.ne_of_mem_erase hk], Finset.sum_ite_eq]
  by_cases h : l = i₀ <;> simp [h, add_comm]

theorem weighted_coordinate_left_inverse {i₀ : ι} {e : ι → ℤ} {u : F} (he : (e i₀ : F) ≠ 0) (hu : u ≠ 0) :
    Matrix.updateCol (1 : Matrix ι ι F) i₀ (fun l => (e l : F) / u) * weighted_coordinate_matrix i₀ e u = 1 := by
  ext i j
  change (Matrix.updateCol (1 : Matrix ι ι F) i₀ _).mulVec (fun k => weighted_coordinate_matrix i₀ e u k j) i = _
  rw [update_col_one_mul_vec]
  by_cases hj : j = i₀
  · subst hj
    by_cases hi : i = j
    · subst hi
      simp [weighted_coordinate_matrix]
      field_simp
    · simp [weighted_coordinate_matrix, hi]
      field_simp
      ring
  · have hj' : i₀ ≠ j := Ne.symm hj
    by_cases hi : i = i₀ <;> simp [weighted_coordinate_matrix, hi, hj, hj', Matrix.one_apply]

variable [NumberField F]

theorem order_eq_of_unit_quotient {w : FinitePlace F} {y u : F} {k : ℤ} (hy : y ≠ 0) (hu : u ≠ 0)
    (polynomial_bound_of_arithmetic_point : order w u = 1) (h₁ : w (y * u ^ (-k)) ≤ 1) (h₂ : w (u ^ k / y) ≤ 1) : order w y = k := by
  have hL := finite_place_norm_pos w
  have filtered_coefficient_height_estimate : 0 < w y := FinitePlace.pos_iff.2 hy
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  rw [map_mul, map_zpow₀] at h₁
  rw [map_div₀, map_zpow₀] at h₂
  have a₁ := Real.log_nonpos (by positivity) h₁
  have a₂ := Real.log_nonpos (by positivity) h₂
  rw [Real.log_mul filtered_coefficient_height_estimate.ne' (by positivity), Real.log_zpow, log_finite_place_eq_neg_order_mul_log_norm w hy, log_finite_place_eq_neg_order_mul_log_norm w hu, polynomial_bound_of_arithmetic_point] at a₁
  rw [Real.log_div (by positivity) filtered_coefficient_height_estimate.ne', Real.log_zpow, log_finite_place_eq_neg_order_mul_log_norm w hy, log_finite_place_eq_neg_order_mul_log_norm w hu, polynomial_bound_of_arithmetic_point] at a₂
  push_cast at a₁ a₂
  have b₁ : (k : ℝ) ≤ order w y := le_of_mul_le_mul_right (by linarith) hL
  have b₂ : (order w y : ℝ) ≤ k := le_of_mul_le_mul_right (by linarith) hL
  exact_mod_cast le_antisymm b₂ b₁

theorem uniformizer_value_eq_inv_norm {w : FinitePlace F} {u : F} (hu : u ≠ 0) (polynomial_bound_of_arithmetic_point : order w u = 1) :
    w u = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)⁻¹ := by
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  have residue_comparison_coordinate_transform : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) :=
    Nat.cast_pos.2 (lt_trans one_pos (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
  have h := log_finite_place_eq_neg_order_mul_log_norm w hu
  rw [polynomial_bound_of_arithmetic_point, Int.cast_one, one_mul, finite_place_log_abs_norm, ← Real.log_inv] at h
  exact Real.log_injOn_pos pu (inv_pos.2 residue_comparison_coordinate_transform) h

end finite_place_coordinate_bound
open finite_place_coordinate_bound

theorem finite_place_coordinates_bounded : finite_place_coordinate_bound := by
  intro F ι _ _ _ _ K D W x J u infinite_place_bounds_1 κ₁ S hx hK w
  obtain ⟨hu, -, h₁, -⟩ := hK
  obtain ⟨⟨-, -, h_loc_1720⟩, -, hS, huw, parabolic_lie_automorphism_exp_of_nilpotent_ad, bounded_field_representation_one⟩ := h₁ w
  have h_mem_1062 := (hu false).1
  by_cases hk : (κ₁ w).kind = 1
  · have he : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0 := Int.cast_ne_zero.2 (h_loc_1720 hk)
    obtain ⟨polynomial_bound_of_arithmetic_point, hwe⟩ := bounded_field_representation_one hk
    have hM := weighted_coordinate_left_inverse he h_mem_1062
    show (valuative_matrix (κ₁ w) (u false)).det ≠ 0 ∧ _
    simp only [valuative_matrix, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    refine ⟨?_, fun i l => ?_, fun hw => absurd (hS hw) (by simp [hk]), fun v wed_100 => ?_⟩
    · exact right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hM, Matrix.det_one])
    · simp only [weighted_coordinate_matrix, Matrix.updateCol_apply]
      split_ifs with hl hi
      · rw [map_div₀, hwe, div_one]
        exact huw
      · rw [show -((κ₁ w).e i : F) = ((-(κ₁ w).e i : ℤ) :
            F) by push_cast; rfl, map_div₀, hwe, div_one]
        exact finite_prime_value_le_one w _
      · rw [Matrix.one_apply]
        split_ifs <;> simp
    · set y : ι → F := fun l => v l / x l
      set t := (weighted_coordinate_matrix (κ₁ w).i₀ (κ₁ w).e (u false)).mulVec y
      have hy : ∀ l, y l = (if l = (κ₁ w).i₀ then 0 else t l) + (κ₁ w).e l / u false * t
          (κ₁ w).i₀ := by
        intro l
        rw [← update_col_one_mul_vec (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) t l]
        simp only [t, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
      refine ⟨t (κ₁ w).i₀ / u false, ?_, fun l => ?_⟩
      · rw [map_div₀, uniformizer_value_eq_inv_norm h_mem_1062 polynomial_bound_of_arithmetic_point, div_inv_eq_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (wed_100 _) (Nat.cast_nonneg _)) (one_mul _).le
      · have ho : order w (x l) = (κ₁ w).e l :=
          order_eq_of_unit_quotient (hx l) h_mem_1062 polynomial_bound_of_arithmetic_point (parabolic_lie_automorphism_exp_of_nilpotent_ad l).1 (by simpa [hk] using (parabolic_lie_automorphism_exp_of_nilpotent_ad l).2)
        rw [ho]
        change w (y l - _) ≤ 1
        rw [hy l, show ∀ a b c d : F, a + b / c * d - d / c * b = a by intros; ring]
        split_ifs
        · simp
        · exact wed_100 l
  · have h1 : valuative_matrix (κ₁ w) (u false) = 1 := by simp [valuative_matrix, hk]
    simp only [h1]
    refine ⟨by simp, fun i l => ?_, fun _ => trivial, fun v wed_100 =>
        ⟨0, by simp, fun l => by simpa using wed_100 l⟩⟩
    rw [Matrix.one_apply]
    split_ifs <;> simp

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.RelativeForm_1
open AbcStatement_1 (ht)

theorem number_field_polynomial_condition_holds_3 : arithmetic_polynomial_coefficient_condition := by
  intro product_index_transfer F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_loc_14065, -, -, -, -, hK, -, -, ht₀⟩ := hP
  have h_loc_8965 : ∀ κ, κ.valuation_weight_bound d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ :=
    fun κ hκ τ => (hC.2.1 κ hκ τ).1
  have hsum := product_index_transfer F (Fin s ⊕ Fin r) φ d.K d.D d.W d.x d.J d.u d.infinite_place_bounds_1 d.κ₁ S ch.shape
    (d.infinite_place_label_1 ch) (d.finite_place_index ch) ch.l₁ e d.t h_loc_14065.ne_zero hK
    (fun w => h_loc_8965 _ (hK.2.1 w).1 _) (fun w => h_loc_8965 _ (hK.2.2.1 w).1 _)
  have blo_104 : d.J ≤ (d.t : ℝ) * ht (d.x ch.l₁) := by
    rw [ht₀]; exact hC.2.2.2
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  calc finrank ℚ F * d.J ≤ finrank ℚ F * ((d.t : ℝ) * ht (d.x ch.l₁)) :=
        mul_le_mul_of_nonneg_left blo_104 hd
    _ = finrank ℚ F * d.t * ht (d.x ch.l₁) := by ring
    _ ≤ _ := hsum

end w_arith.FixedDegree_1

end
