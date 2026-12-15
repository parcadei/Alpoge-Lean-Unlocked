import P.AdmissibleHeightIndexOfAdaptedBasis_M21329
import P.FinitePlaceWeightEstimate_M10743
import P.ResidueCongrMul_M48751

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial NumberField Module Height w_arith.V.EffectiveForm_1 w_arith.MonotoneChainCompleteness
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition)

namespace valuation_upper_bound

private theorem valuation_inv_and_ne_zero {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) {x : K}
    (hx : x ∈ z.A) (hi : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := residue_congr_mul z hx hi
  rw [mul_inv_cancel₀ h0, val_100] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem derivation_aeval_option {K ι : Type} [Field K] [CharZero K] [Fintype ι] (d : Derivation ℚ K K)
    (g : ι → K) (P : MvPolynomial ι ℤ) : d (aeval g P) = ∑ i, aeval g (pderiv i P) * d (g i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C n =>
    have h : aeval g (C n : MvPolynomial ι ℤ) = algebraMap ℚ K (n : ℚ) := by simp
    rw [h, d.map_algebraMap]
    simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    have h1 : ∀ j, aeval g (pderiv j (p * X i)) =
        aeval g (pderiv j p) * g i + if i = j then aeval g p else 0 := by
      intro j
      rw [pderiv_mul, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    simp only [h1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem genus_bound_pos_and_double_le (a : ℕ) : 1 ≤ submodule_dimension_bound_of_span a 2 ∧ submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 2 + 1 ≤ submodule_dimension_bound_of_span a 3 := by
  unfold submodule_dimension_bound_of_span
  have h : 1000 ≤ 1000 * (a + 1) := by omega
  set c := 1000 * (a + 1)
  refine ⟨Nat.one_le_pow _ _ (by omega), ?_⟩
  have h2 : 1 ≤ c ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : c ^ 3 = c * c ^ 2 := by ring
  nlinarith

private theorem polynomial_size_bounds_mono_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem arithmetic_scale_mono {F : Type} [Field F] {𝒢 : Germ F} {a X L k L' k' : ℕ}
    (h : 𝒢.ArithmeticScaleConditions a X L k) (hL : L ≤ L') (hc : L' + submodule_dimension_bound_of_span a k' ≤ L + submodule_dimension_bound_of_span a k) :
    𝒢.ArithmeticScaleConditions a X L' k' := by
  obtain ⟨hs, ha, hX, hH⟩ := h
  refine ⟨hs, ha.trans hL, hX, fun H eva_108 hS => hH H eva_108 ⟨hS.1.trans (polynomial_size_bounds_mono_2 hc), ?_⟩⟩
  exact hS.2.trans (Nat.pow_le_pow_right (by omega) (polynomial_size_bounds_mono_2 hc))

private theorem derivation_jacobian_apply {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    (u : Fin s → K) : der_108 D u = (Matrix.of fun a i => D a (u i)).det * ∏ i, (u i)⁻¹ := by
  unfold der_108
  rw [← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext a i
  simp [Matrix.mul_diagonal, div_eq_mul_inv]

end valuation_upper_bound

open valuation_upper_bound in
theorem valuation_upper_bound_holds : valuation_upper_bound := by
  intro hPL h_loc_8440 h_le_2234 hlo_138 e err hDF F _ _ 𝒢 n a L β Φ hsn hR hβ hΦ hreg
  classical
  obtain ⟨nor_101, hc3⟩ := genus_bound_pos_and_double_le a
  have hsa : 𝒢.s ≤ a := hR.1
  have h_le_389 : 𝒢.ArithmeticScaleConditions a 2 L 2 :=
    arithmetic_scale_mono hR le_rfl (by have := genus_bound_mono a (show 2 ≤ 3 by norm_num); omega)
  have hlo_118 : 𝒢.ArithmeticScaleConditions a 2 L 0 := arithmetic_scale_mono hR le_rfl (by simp only [genus_bound_zero]; omega)
  have h_loc_16710 : 𝒢.ArithmeticScaleConditions a 2 (L + submodule_dimension_bound_of_span a 2) 2 := arithmetic_scale_mono hR (by omega) (by omega)
  have h_loc_22411 : 𝒢.ArithmeticScaleConditions a 2 (L + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 2) 0 :=
    arithmetic_scale_mono hR (by omega) (by simp only [genus_bound_zero]; omega)
  have h_loc_13296 := h_loc_8440 F 𝒢 a 2 L
  have h_loc_7190 : ∀ i, 𝒢.EquivariantDomainMap 2 L (𝒢.T i) := (h_loc_13296.2.1 le_rfl).2
  have h_loc_10976 : ∀ s i, 𝒢.EquivariantDomainMap 2 L (𝒢.D s (𝒢.T i)) := (h_loc_13296.2.1 le_rfl).1.2
  have h_mem_380 : ∀ i, 𝒢.T i ∈ 𝒢.z.A := 𝒢.mem
  have h_loc_8417 : ∀ s (f : 𝒢.K), 𝒢.EquivariantDomainMap 2 L f → 𝒢.EquivariantDomainMap 2 (L + submodule_dimension_bound_of_span a 2) (𝒢.D s f) :=
    fun s f hf => h_loc_13296.2.2.2.2.2.1 f (𝒢.D s) h_le_389 hf (h_loc_10976 s)
  have exists_mvpolynomial_of_bivariate : ∀ u : Φ, ∃ P : MvPolynomial (Option (Fin 𝒢.s)) ℤ, projective_point_field_condition 2 (size (L + submodule_dimension_bound_of_span a 2)) P ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (u : 𝒢.K) 𝒢.T) P = 0 ∧
      aeval (fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (u : 𝒢.K) 𝒢.T)) (pderiv none P) ≠ 0 := by
    intro u
    refine (hlo_138 F 𝒢 (Fin 𝒢.s) 𝒢.T).2 a 2 L u h_le_389 𝒢.basis.1 h_loc_7190 (hreg u u.2) fun d hd => ?_
    rw [h_loc_13296.2.2.1 d]
    simp [hd]
  choose P h_arg_10265 h_loc_11745 h_arg_3684 using exists_mvpolynomial_of_bivariate
  let x : Fin 𝒢.s ⊕ Φ → F := Sum.elim (fun i => 𝒢.z.val (𝒢.T i)) fun u => 𝒢.z.val (u : 𝒢.K)
  let v : Fin 𝒢.s → Fin 𝒢.s ⊕ Φ → F := fun s =>
    Sum.elim (fun t => if s = t then 1 else 0) fun u => 𝒢.z.val (𝒢.D s (u : 𝒢.K))
  let f : Φ → Option (Fin 𝒢.s) → Fin 𝒢.s ⊕ Φ := fun l o => o.elim (.inr l) .inl
  have hf : ∀ l, Function.Injective (f l) := by
    intro l o₁ o₂ h
    rcases o₁ with _ | t₁ <;> rcases o₂ with _ | t₂
    · rfl
    · exact absurd h (by simp [f])
    · exact absurd h (by simp [f])
    · simp only [f, Option.elim_some, Sum.inl.injEq] at h
      rw [h]
  have hxf : ∀ l, x ∘ f l = fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (l : 𝒢.K) 𝒢.T) := by
    intro l
    funext o
    cases o <;> rfl
  have hgA : ∀ (l : Φ) (o : Option (Fin 𝒢.s)), o.elim (l : 𝒢.K) 𝒢.T ∈ 𝒢.z.A := by
    intro l o
    cases o with
    | none => exact (hreg l l.2).1
    | some t => exact h_mem_380 t
  have com_102 : ∀ (l : Φ) (Q : MvPolynomial (Option (Fin 𝒢.s)) ℤ), aeval (x ∘ f l) Q =
      𝒢.z.val (aeval (fun o : Option (Fin 𝒢.s) => o.elim (l : 𝒢.K) 𝒢.T) Q) := by
    intro l Q
    rw [hxf, (place_aeval 𝒢.z _ (hgA l) Q).2]
    rfl
  have hdiag : ∀ l, collapse_dual_numbers P l = rename (f l) (P l) := fun _ => rfl
  have hpd : ∀ l o, pderiv (f l o) (collapse_dual_numbers P l) = rename (f l) (pderiv o (P l)) :=
    fun l o => by rw [hdiag, pderiv_rename (hf l)]
  have h_loc_10581 : ∀ (l j : Φ), j ≠ l → pderiv (.inr j) (collapse_dual_numbers P l) = 0 := by
    intro l j hjl
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename (f l) (P l) hm)
    cases o with
    | none => exact hjl (Sum.inr_injective ho).symm
    | some t => cases ho
  have house_zero_2 : 𝒢.z.val 0 = 0 := place_val_zero 𝒢.z
  have htan : Tangent_1 (collapse_dual_numbers P) x v := by
    refine ⟨fun l => ?_, ?_, fun _ _ => rfl, fun s l => ?_⟩
    · rw [hdiag, aeval_rename, com_102, h_loc_11745, house_zero_2]
    · have hM : (Matrix.of fun i j : Φ => aeval x (pderiv (.inr j) (collapse_dual_numbers P i))) =
          Matrix.diagonal fun i => aeval (x ∘ f i) (pderiv none (P i)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.of_apply, Matrix.diagonal_apply_eq]
          rw [show (Sum.inr i : Fin 𝒢.s ⊕ Φ) = f i none from rfl, hpd, aeval_rename]
        · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ hij, h_loc_10581 i j (Ne.symm hij), map_zero]
      rw [hM, Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      rw [hxf]
      exact h_arg_3684 i
    · rw [Fintype.sum_sum_type,
        Finset.sum_eq_single l (fun j _ hj => by rw [h_loc_10581 l j hj, map_zero, mul_zero]) (by simp)]
      have hinl : ∀ t, pderiv (Sum.inl t) (collapse_dual_numbers P l) = rename (f l) (pderiv (some t) (P l)) :=
        fun t => hpd l (some t)
      have hinr : pderiv (Sum.inr l) (collapse_dual_numbers P l) = rename (f l) (pderiv none (P l)) := hpd l none
      simp only [hinl, hinr, aeval_rename, com_102]
      simp only [v, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      set g : Option (Fin 𝒢.s) → 𝒢.K := fun o => o.elim (l : 𝒢.K) 𝒢.T
      have hchain := derivation_aeval_option (𝒢.D s) g (P l)
      rw [h_loc_11745 l, map_zero, Fintype.sum_option] at hchain
      have h_loc_22779 : ∀ t, 𝒢.D s (𝒢.T t) = if s = t then 1 else 0 := 𝒢.dual s
      have hg0 : g none = l := rfl
      have hgs : ∀ t, g (some t) = 𝒢.T t := fun _ => rfl
      simp only [hg0, hgs, h_loc_22779, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true] at hchain
      have hA1 := (place_aeval 𝒢.z g (hgA l) (pderiv none (P l))).1
      have hA2 := (place_aeval 𝒢.z g (hgA l) (pderiv (some s) (P l))).1
      have hDA : 𝒢.D s (l : 𝒢.K) ∈ 𝒢.z.A := (h_loc_8417 s _ (hreg l l.2)).1
      have := congrArg 𝒢.z.val hchain
      rw [house_zero_2, has_value_at_add 𝒢.z (mul_mem hA1 hDA) hA2, residue_congr_mul 𝒢.z hA1 hDA] at this
      linear_combination -this
  rcases hDF n β (Fin 𝒢.s) Φ P (by simpa using hsn) (by simpa using hΦ)
    (fun l => ⟨(h_arg_10265 l).1.trans (le_trans (by rfl) (by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hβ
        simpa [size] using this)),
      (h_arg_10265 l).2.trans (Nat.pow_le_pow_right (by norm_num) (by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hβ
        simpa [size] using this))⟩) F x v htan with hE | h_loc_3471
  · exact Or.inl hE
  refine Or.inr fun N ℓ hℓ hfr => ?_
  choose U h_arg_2942 h_le_1487 h_arg_13515 using hfr
  have hlo_102 : ∀ (u : Fin 𝒢.s → 𝒢.K) (hu : ∀ i, u i ∈ Φ), der_108 𝒢.D u ≠ 0 →
      coordinate_minor x v (fun t => .inr ⟨u t, hu t⟩) = 𝒢.z.val (der_108 𝒢.D u) ∧
        coordinate_minor x v (fun t => .inr ⟨u t, hu t⟩) ≠ 0 := by
    intro u hu blo_104
    have h_loc_17495 : ∀ i, 𝒢.EquivariantDomainMap 2 L (u i) := fun i => hreg _ (hu i)
    have hu0 : ∀ i, u i ≠ 0 := by
      intro i h0
      apply blo_104
      unfold der_108
      exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]
    have hinv : ∀ i, 𝒢.EquivariantDomainMap 2 (L + 1) (u i)⁻¹ := fun i => (h_loc_13296.2.2.2.2.1 (u i) hlo_118 (h_loc_17495 i)).2
    have h_loc_3417 : ∀ i, 𝒢.z.val (u i) ≠ 0 := fun i => (h_loc_13296.2.2.2.2.1 (u i) hlo_118 (h_loc_17495 i)).1 (hu0 i)
    have h_loc_14607 : ∀ b i, 𝒢.EquivariantDomainMap 2 (L + submodule_dimension_bound_of_span a 2) (𝒢.D b (u i)) := fun b i => h_loc_8417 b _ (h_loc_17495 i)
    have h_mem_252 : ∀ b i, (Matrix.of fun b i => 𝒢.D b (u i) / u i) b i ∈ 𝒢.z.A := fun b i => by
      rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (h_loc_14607 b i).1 (hinv i).1
    have heq : coordinate_minor x v (fun t => .inr ⟨u t, hu t⟩) = 𝒢.z.val (der_108 𝒢.D u) := by
      unfold coordinate_minor der_108
      rw [(det_mem_and_map_1 𝒢.z _ h_mem_252).2]
      congr 1
      ext b i
      simp only [Matrix.of_apply, Matrix.map_apply, v, x, Sum.elim_inr, div_eq_mul_inv]
      rw [residue_congr_mul 𝒢.z (h_loc_14607 b i).1 (hinv i).1, valuation_inv_and_ne_zero 𝒢.z (h_loc_17495 i).1 (hinv i).1 (hu0 i)]
    refine ⟨heq, ?_⟩
    let M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b i => 𝒢.D b (u i)
    have dif_105 := (h_le_2234 F 𝒢 a 2 (L + submodule_dimension_bound_of_span a 2) h_loc_16710).2.1 (Fin 𝒢.s) M (by simpa using hsa)
      fun b i => h_loc_14607 b i
    have hJ' := blo_104
    rw [derivation_jacobian_apply] at hJ'
    have h_loc_2247 : 𝒢.z.val M.det ≠ 0 :=
      ((h_loc_8440 F 𝒢 a 2 (L + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 2)).2.2.2.2.1 _ h_loc_22411 dif_105.1).1 (left_ne_zero_of_mul hJ')
    have height_bound_prod := has_value_at_prod 𝒢.z Finset.univ (fun i => (u i)⁻¹) fun i _ => (hinv i).1
    rw [heq, derivation_jacobian_apply, residue_congr_mul 𝒢.z dif_105.1.1 height_bound_prod.1, height_bound_prod.2]
    refine mul_ne_zero h_loc_2247 (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    rw [valuation_inv_and_ne_zero 𝒢.z (h_loc_17495 i).1 (hinv i).1 (hu0 i)]
    exact inv_ne_zero (h_loc_3417 i)
  let B := {I : Fin 𝒢.s → Fin 𝒢.s ⊕ Φ // coordinate_minor x v I ≠ 0}
  let c : Place_1 F → B := fun w => ⟨fun t => .inr ⟨U w t, h_arg_2942 w t⟩, (hlo_102 (U w) (h_arg_2942 w) (h_le_1487 w)).2⟩
  have hxB : ∀ (I : B) t, x (I.1 t) ≠ 0 := by
    intro I t h0
    apply I.2
    unfold coordinate_minor
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0]
  have key := valuation_product_condition_2.finite_place_weight_estimate_1 hPL (fun I : B => coordinate_minor x v I.1)
    (fun (I : B) t => x (I.1 t)) (fun I => I.2) hxB c N ℓ hℓ fun w => by
      have h := h_arg_13515 w
      rw [← (hlo_102 (U w) (h_arg_2942 w) (h_le_1487 w)).1] at h
      exact h
  have hF := h_loc_3471 (fun w => (c (.inl w)).1) (fun w => (c (.inr w)).1) (fun w => (c _).2)
    fun w => (c _).2
  change _ ≤ 1 / 2 ^ β * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) + _ at hF
  have pairing_sub_left : adelic_height (fun I : B => coordinate_minor x v I.1) (fun (I : B) t => x (I.1 t))
      (fun w => c (.inl w)) (fun w => c (.inr w)) = adelic_height (coordinate_minor x v) (fun I s => x (I s))
      (fun w => (c (.inl w)).1) (fun w => (c (.inr w)).1) := rfl
  linarith

end w_arith.V.number_field_polynomial_2
