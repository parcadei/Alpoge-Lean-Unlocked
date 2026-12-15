import P.ModularScaleParameters_M54040
import P.ExistsUnimodularOfEvalIndependent_M85080

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Matrix

namespace finite_place_matrix_reduction

theorem place_mul_vec_le_height {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}
    (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ matrix_vector_height V a :=
  (le_ciSup (Set.finite_range fun l => w ((V *ᵥ a) l)).bddAbove l).trans
    (le_ciSup (Set.finite_range fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l)).bddAbove w)

theorem exists_left_inverse_of_injective_mul_vec {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι] {s : ℕ}
    (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    ∃ U : Matrix (Fin s) ι F, ∀ a, U *ᵥ (V *ᵥ a) = a := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin V)
    (LinearMap.ker_eq_bot.2 hV)
  refine ⟨LinearMap.toMatrix' g, fun a => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact congrArg (fun f => f a) hg

theorem cubic_splitting_estimate {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}
    (V : Matrix ι (Fin s) F) (U : Matrix (Fin s) ι F)
    (hU : ∀ a, U *ᵥ (V *ᵥ a) = a) (a : Fin s → F) (R : ℝ) (ha : matrix_vector_height V a ≤ R)
    (w : InfinitePlace F) (k : Fin s) :
    w (a k) ≤ (∑ l, w (U k l)) * max R 0 := by
  have hk : a k = ∑ l, U k l * (V *ᵥ a) l := by
    conv_lhs => rw [← hU a]
    rfl
  rw [hk, Finset.sum_mul]
  refine (w.1.sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left (((place_mul_vec_le_height V a w l).trans ha).trans (le_max_left _ _))
    (AbsoluteValue.nonneg _ _)

end finite_place_matrix_reduction

open finite_place_matrix_reduction in
theorem finite_place_reduction : finite_place_matrix_reduction := by
  intro hden F ι _ _ _ _ s V Φ S hst R
  obtain ⟨N, hN, hint⟩ := hden F ι s V Φ S hst
  obtain ⟨U, hU⟩ := exists_left_inverse_of_injective_mul_vec V hst.1
  set B : ℝ := N * ∑ k, ∑ φ : F →+* ℂ, (∑ l, InfinitePlace.mk φ (U k l)) * max R 0
  have hfin : (Set.univ.pi fun _ : Fin s =>
      {x : F | IsIntegral ℤ x ∧ ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B}).Finite :=
    Set.Finite.pi fun _ => Embeddings.finite_of_norm_le F ℂ B
  have lie_103 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hinj : Function.Injective fun a : Fin s → F => fun k => (N : F) * a k := fun a b h =>
    funext fun k => mul_left_cancel₀ lie_103 (congrFun h k)
  refine (hfin.preimage hinj.injOn).subset fun a ⟨hai, h_mem_925⟩ => ?_
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, true_implies]
  intro k
  refine ⟨hint a hai k, fun φ => ?_⟩
  have hnn : ∀ k' (φ' : F →+* ℂ), 0 ≤ (∑ l, InfinitePlace.mk φ' (U k' l)) * max R 0 :=
    fun _ _ => mul_nonneg (Finset.sum_nonneg fun _ _ => AbsoluteValue.nonneg _ _)
      (le_max_right _ _)
  have h1 : ‖φ (a k)‖ ≤ (∑ l, InfinitePlace.mk φ (U k l)) * max R 0 := by
    rw [← InfinitePlace.apply]
    exact cubic_splitting_estimate V U hU a R h_mem_925 _ k
  have h2 : (∑ l, InfinitePlace.mk φ (U k l)) * max R 0 ≤
      ∑ k', ∑ φ' : F →+* ℂ, (∑ l, InfinitePlace.mk φ' (U k' l)) * max R 0 :=
    (Finset.single_le_sum (f := fun φ' : F →+* ℂ => (∑ l, InfinitePlace.mk φ' (U k l)) * max R 0)
      (fun φ' _ => hnn k φ') (Finset.mem_univ φ)).trans
      (Finset.single_le_sum (f := fun k' => ∑ φ' : F →+* ℂ,
        (∑ l, InfinitePlace.mk φ' (U k' l)) * max R 0)
        (fun k' _ => Finset.sum_nonneg fun φ' _ => hnn k' φ') (Finset.mem_univ k))
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg N)

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module Matrix
open w_arith.Roth_1.Subspace_1 (successive_span finrank_successive_span prefix_span_eq_successive_span)

namespace integral_field_of_number_field_integrality
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

theorem valuation_le_one_of_is_integral (w : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  have h := FinitePlace.norm_le_one (K := F) (FinitePlace.maximalIdeal w) (⟨x, hx⟩ : 𝓞 F)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

theorem exists_nonvanishing_specialization (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ (w : FinitePlace F) l j, w ((c : F) * (Φ w * V) l j) ≤ 1 := by
  classical
  let M : Option S → Matrix ι (Fin s) F := fun o => o.elim V fun w => Φ w * V
  obtain ⟨c, hc, hint⟩ := exists_integral_multiples ℤ ℚ
    (Finset.univ.image fun p : Option S × ι × Fin s => M p.1 p.2.1 p.2.2)
  refine ⟨c, hc, fun w l j => ?_⟩
  obtain ⟨o, ho⟩ : ∃ o, Φ w * V = M o := by
    by_cases hw : w ∈ S
    · exact ⟨some ⟨w, hw⟩, rfl⟩
    · exact ⟨none, by simp [M, hΦ w hw]⟩
  rw [ho, ← zsmul_eq_mul]
  exact valuation_le_one_of_is_integral w (hint _ (Finset.mem_image_of_mem _ (Finset.mem_univ (o, l, j))))

theorem exists_lattice_point_outside_submodule (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) {W : Submodule F (Fin s → F)}
    (hW : W ≠ ⊤) : ∃ z ∈ finite_place_lattice V Φ, z ∉ W := by
  obtain ⟨c, hc, nonvanishing_on_closed_ball_of_frequently⟩ := exists_nonvanishing_specialization V Φ S hΦ
  have hc' : (c : F) ≠ 0 := Int.cast_ne_zero.mpr hc
  obtain ⟨j, hj⟩ : ∃ j : Fin s, (Pi.single j (1 : F) : Fin s → F) ∉ W := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_top_iff, ← (Pi.basisFun F (Fin s)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using h j
  refine ⟨Pi.single j (c : F), fun w l => ?_, fun h => hj ?_⟩
  · have h1 : ((Φ w * V) *ᵥ Pi.single j (c : F)) l = (c : F) * (Φ w * V) l j := by
      simp [Matrix.mulVec, dotProduct_single, mul_comm]
    rw [h1]
    exact nonvanishing_on_closed_ball_of_frequently w l j
  · have h' : (c : F) • (Pi.single j (1 : F) : Fin s → F) ∈ W := by
      rwa [← Pi.single_smul, smul_eq_mul, mul_one]
    exact (Submodule.smul_mem_iff W hc').mp h'

theorem exists_minimal_lattice_point (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1)
    (hfin : ∀ R : ℝ, {a | a ∈ finite_place_lattice V Φ ∧ matrix_vector_height V a ≤ R}.Finite)
    {W : Submodule F (Fin s → F)} (hW : W ≠ ⊤) :
    ∃ y ∈ finite_place_lattice V Φ, y ∉ W ∧
      ∀ z ∈ finite_place_lattice V Φ, z ∉ W → matrix_vector_height V y ≤ matrix_vector_height V z := by
  obtain ⟨z₀, hz₀, h_arg_10851⟩ := exists_lattice_point_outside_submodule V Φ S hΦ hW
  have hf : {z | (z ∈ finite_place_lattice V Φ ∧ z ∉ W) ∧ matrix_vector_height V z ≤ matrix_vector_height V z₀}.Finite :=
    (hfin (matrix_vector_height V z₀)).subset fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨y, ⟨⟨hy, h_loc_1835⟩, h_arg_7386⟩, stable_subspace_of_commuting_span⟩ :=
    Set.exists_min_image _ (matrix_vector_height V) hf ⟨z₀, ⟨hz₀, h_arg_10851⟩, le_rfl⟩
  refine ⟨y, hy, h_loc_1835, fun z hz h_mem_2367 => ?_⟩
  by_cases h : matrix_vector_height V z ≤ matrix_vector_height V z₀
  · exact stable_subspace_of_commuting_span z ⟨⟨hz, h_mem_2367⟩, h⟩
  · exact h_arg_7386.trans (not_le.mp h).le

end integral_field_of_number_field_integrality

open integral_field_of_number_field_integrality in
theorem integral_element_property : integral_field_of_number_field_integrality := by
  intro hfin F ι _ _ _ _ s V Φ S hst
  have hΦ : ∀ w ∉ S, Φ w = 1 := fun w hw => (hst.2 w).2.2 hw
  have hex : ∀ U : Submodule F (Fin s → F), U ≠ ⊤ → ∃ y ∈ finite_place_lattice V Φ, y ∉ U ∧
      ∀ z ∈ finite_place_lattice V Φ, z ∉ U → matrix_vector_height V y ≤ matrix_vector_height V z :=
    fun U hU => exists_minimal_lattice_point V Φ S hΦ (hfin F ι s V Φ S hst) hU
  choose! g hgl hgU h_arg_11152 using hex
  set x : Fin s → Fin s → F := fun i => g (successive_span g i.val)
  have hrank := finrank_successive_span g hgU
  have h_loc_10960 := prefix_span_eq_successive_span g
  have eva_108 : ∀ k < s, successive_span g k ≠ ⊤ := by
    intro k hk h
    have := hrank k hk.le
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega
  have hli : LinearIndependent F x := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have htop : successive_span g s = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank s le_rfl, Module.finrank_fin_fun])
      have hr : Set.range x = x '' {j : Fin s | j.val < s} := by
        rw [← Set.image_univ]
        congr 1
        ext j
        simp
      rw [hr, ← htop, ← h_loc_10960 s le_rfl]
      rfl
    · simp
  refine ⟨(Matrix.of x)ᵀ, ?_, fun k => ?_⟩
  · rw [det_transpose]
    exact ((Matrix.linearIndependent_rows_iff_isUnit.mp hli).map detMonoidHom).ne_zero
  · have hk := eva_108 k.val k.isLt
    refine ⟨hgl _ hk, fun z hz hzf => h_arg_11152 _ hk z hz ?_⟩
    rw [← h_loc_10960 k.val k.isLt.le]
    exact hzf

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1

theorem matrix_column_height_mono_of_compatibility : monotone_column_height_of_compatible_matrix := by
  intro F ι _ _ _ _ s V Φ C hC k k' hkk'
  obtain ⟨dif_105, stable_subspace_of_commuting_span⟩ := hC
  have hind : LinearIndependent F fun k i => C i k :=
    Matrix.linearIndependent_cols_of_det_ne_zero dif_105
  have hout : k' ∉ {k'' : Fin s | k'' < k} := fun h => absurd hkk' (not_le.mpr h)
  exact (stable_subspace_of_commuting_span k).2 _ (stable_subspace_of_commuting_span k').1 (hind.notMem_span_image hout)

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module Matrix
open w_arith.AllDegreesForm_1 (logarithmic_field_height logarithmic_height_finite_place_condition)
open AbcStatement_1 (ht)

namespace arithmetic_integrality_condition_1

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_eval_bound (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal w) x

theorem finite_place_sum_le_one (w : FinitePlace F) {α : Type} (s : Finset α) (f : α → F)
    (hf : ∀ a ∈ s, w (f a) ≤ 1) : w (∑ a ∈ s, f a) ≤ 1 :=
  Finset.sum_induction f (fun x => w x ≤ 1)
    (fun x y hx hy => (FinitePlace.add_le w x y).trans (max_le hx hy)) (by simp) hf

theorem infinite_place_apply_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem house_le_exp_height (x : 𝓞 F) : house (x : F) ≤ Real.exp (w_arith.translated_modular_norm.lie_hom_of_commutator x) := by
  rw [w_arith.translated_modular_norm.lie_hom_of_commutator, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

end arithmetic_integrality_condition_1

theorem arithmetic_integrality : arithmetic_integrality_condition_1 := by
  intro hB F ι _ _ _ _ s V Φ S hS C hC k
  obtain ⟨m, y, hm, -, hy⟩ := hB F (ι × Fin s) Finset.univ (fun p => V p.1 p.2)
  have hm' : (m : F) ≠ 0 := by exact_mod_cast hm
  have hsum : ∑ p ∈ (Finset.univ : Finset (ι × Fin s)), ht (V p.1 p.2) =
      ∑ l, ∑ a, ht (V l a) := Fintype.sum_prod_type _
  have hmul : ∀ i, V *ᵥ Pi.single i (m : F) = fun l => (y (l, i) : F) := by
    intro i
    ext l
    rw [(hy (l, i) (Finset.mem_univ _)).1, mulVec_single]
    simp [mul_comm]
  have hint : ∀ i, Pi.single i (m : F) ∈ finite_place_lattice V Φ := by
    intro i w l
    rw [← mulVec_mulVec, hmul i]
    simp only [mulVec, dotProduct]
    refine arithmetic_integrality_condition_1.finite_place_sum_le_one w _ _ (fun j _ => ?_)
    rw [map_mul]
    calc w (Φ w l j) * w (y (j, i) : F) ≤ 1 * 1 :=
          mul_le_mul ((hS.2 w).2.1 l j) (arithmetic_integrality_condition_1.finite_place_eval_bound w _)
            (apply_nonneg _ _) zero_le_one
      _ = 1 := one_mul 1
  have hsize : ∀ i, matrix_vector_height V (Pi.single i (m : F)) ≤
      Real.exp (∑ l, ∑ a, ht (V l a) + 2 * logarithmic_field_height F) := by
    intro i
    rw [matrix_vector_height, hmul i]
    refine Real.iSup_le (fun w => Real.iSup_le (fun l => ?_) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    refine (arithmetic_integrality_condition_1.infinite_place_apply_le_house w _).trans
      ((arithmetic_integrality_condition_1.house_le_exp_height _).trans (Real.exp_le_exp.2 ?_))
    have h := (hy (l, i) (Finset.mem_univ _)).2
    rwa [hsum] at h
  obtain ⟨i, hi⟩ : ∃ i, Pi.single i (m : F) ∉
      Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) := by
    classical
    by_contra eva_108
    have h : ∀ i, Pi.single i (m : F) ∈
        Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) :=
      fun i => by_contra fun hi => eva_108 ⟨i, hi⟩
    set W := Submodule.span F ((fun k' i => C i k') '' {k' | k' < k})
    have htop : W = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun F (Fin s)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have e : Pi.basisFun F (Fin s) j = (m : F)⁻¹ • Pi.single j (m : F) := by
        ext l
        by_cases hl : l = j <;> simp [hl, hm']
      rw [e]
      exact W.smul_mem _ (h j)
    have hle : finrank F W ≤ k := by
      have h1 := finrank_span_finset_le_card (R := F)
        ((Finset.Iio k).image (fun k' (i : Fin s) => C i k'))
      have h2 : (((Finset.Iio k).image (fun k' (i : Fin s) => C i k') : Finset (Fin s → F)) :
          Set (Fin s → F)) = (fun k' i => C i k') '' {k' | k' < k} := by
        rw [Finset.coe_image, Finset.coe_Iio]
        rfl
      rw [h2] at h1
      exact h1.trans (Finset.card_image_le.trans (Fin.card_Iio k).le)
    rw [htop, finrank_top, Module.finrank_fin_fun] at hle
    exact absurd k.isLt (not_lt.2 hle)
  exact ((hC.2 k).2 _ (hint i) hi).trans (hsize i)

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module Matrix
open w_arith.One (lead)

namespace integral_basis_of_absolute_bounds
variable {F ι : Type} [Field F] {s : ℕ}

theorem mul_initial_columns [Fintype ι] (A : Matrix ι ι F) (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    A * initial_matrix_columns V C j = (A * (V * C)).submatrix id (Fin.castLE j.is_le) := by
  ext i k
  simp [initial_matrix_columns, Matrix.mul_apply]

theorem formally_etale_derivation_extension (τ₀ : Fin s → ι) (j : Fin (s + 1)) (τ : Fin j → ι) :
    ∃ τ' : Fin s → ι, τ' ∘ Fin.castLE j.is_le = τ := by
  refine ⟨fun k => if h : k.val < j.val then τ ⟨k.val, h⟩ else τ₀ k, ?_⟩
  funext k
  simp [Fin.castLE, k.isLt]

theorem nonempty_index_map_of_injective_mul_vec [Fintype ι] (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    Nonempty (Fin s → ι) := by
  by_cases hι : Nonempty ι
  · exact ⟨fun _ => hι.some⟩
  · rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      exact ⟨Fin.elim0⟩
    · exfalso
      have eva_108 : (Pi.single (⟨0, hs⟩ : Fin s) (1 : F) : Fin s → F) ≠ 0 := by
        intro h
        have := congrFun h ⟨0, hs⟩
        simp at this
      exact eva_108 (hV (funext fun i => (hι ⟨i⟩).elim))

theorem sum_eq_sum_cast_le_of_tail_zero (j : Fin (s + 1)) (f : Fin s → ℝ) :
    ∑ k : Fin j, f (Fin.castLE j.is_le k) = ∑ k : Fin s with k.val < j.val, f k := by
  refine Finset.sum_nbij (fun k => Fin.castLE j.is_le k) ?_ ?_ ?_ ?_
  · intro k _
    simp [Fin.castLE, k.isLt]
  · intro a _ b _ h
    exact Fin.castLE_injective _ h
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
    exact ⟨⟨k.val, hk⟩, by simp, rfl⟩
  · intro k _
    rfl

end integral_basis_of_absolute_bounds

open integral_basis_of_absolute_bounds in
theorem uniform_place_bound_holds : integral_basis_of_absolute_bounds := by
  intro h_mem_2065 submodule_integrality F ι _ _ _ _ s V Φ S hSt C hC j T o o' ho ho'
  obtain ⟨h_arg_14331, analytic_differentiability_13, log_height_le_of_size_bound⟩ := h_mem_2065 F ι s V Φ S hSt C hC j
  obtain ⟨τ₀⟩ := nonempty_index_map_of_injective_mul_vec V hSt.1
  have key := submodule_integrality F ι j (initial_matrix_columns V C j) Φ S h_arg_14331 analytic_differentiability_13 T o o' ?_ ?_
  · rw [← sum_eq_sum_cast_le_of_tail_zero j (fun k => Real.log (matrix_vector_height V (fun i => C i k)))]
    simpa only [log_height_le_of_size_bound] using key
  · intro w hw τ
    obtain ⟨τ', hτ'⟩ := formally_etale_derivation_extension τ₀ j τ
    have h := ho w hw τ'
    rw [mul_initial_columns, Matrix.submatrix_submatrix, ← hτ']
    simpa [lead] using h
  · intro w τ
    obtain ⟨τ', hτ'⟩ := formally_etale_derivation_extension τ₀ j τ
    have h := ho' w τ'
    rw [← hτ']
    simpa [lead, initial_matrix_columns, Matrix.submatrix_submatrix] using h

end w_arith.FixedDegree_1

end

namespace w_arith.FixedDegree_1
open Module Matrix

namespace exists_nonsingular_row_minor

variable {L ι : Type} [Field L] [Fintype ι] {n : ℕ}

theorem span_rows_eq_top_of_injective (M : Matrix ι (Fin n) L) (h : Function.Injective M.mulVec) :
    Submodule.span L (Set.range M.row) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank]
  exact LinearMap.finrank_range_of_inj (f := M.mulVecLin) h

end exists_nonsingular_row_minor

open exists_nonsingular_row_minor in
theorem exists_invertible_row_minor : exists_nonsingular_row_minor := by
  intro L ι _ _ _ n M h
  obtain ⟨κ, a, ha, hlo_136, hli⟩ := exists_linearIndependent' L M.row
  rw [span_rows_eq_top_of_injective M h] at hlo_136
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  let b := Basis.mk hli hlo_136.ge
  have hcard : Fintype.card κ = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent L (M.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrows) |>.ne_zero

end w_arith.FixedDegree_1

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Matrix

namespace archimedean_matrix_bound

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}

theorem place_mul_vec_le_height (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ matrix_vector_height V a :=
  (le_ciSup (f := fun l => w ((V *ᵥ a) l)) (Set.finite_range _).bddAbove l).trans
    (le_ciSup (f := fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l))
      (Set.finite_range _).bddAbove w)

theorem matrix_vector_height_pos (V : Matrix ι (Fin s) F) (a : Fin s → F) (hV : Function.Injective V.mulVec)
    (ha : a ≠ 0) : 0 < matrix_vector_height V a := by
  have polynomial_degree_condition_holds_11 : V *ᵥ a ≠ 0 := fun h => ha (hV (by rw [h, Matrix.mulVec_zero]))
  obtain ⟨l, hl⟩ := Function.ne_iff.mp polynomial_degree_condition_holds_11
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact (w.pos_iff.mpr hl).trans_le (place_mul_vec_le_height V a w l)

end archimedean_matrix_bound

theorem archimedean_matrix_estimate : archimedean_matrix_bound := fun _ _ _ _ _ _ _ V a =>
  ⟨archimedean_matrix_bound.place_mul_vec_le_height V a, archimedean_matrix_bound.matrix_vector_height_pos V a⟩

end w_arith.FixedDegree_1

end
