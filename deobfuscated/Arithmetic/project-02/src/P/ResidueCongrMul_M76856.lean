module
public import P.ExistsSubsetShiftOfNormLe_M00107
public import P.LargeDegreePowerBounds_M52933
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AbcStatement_1 NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.V.SchemeSetting_1 ProperIntegralVariety
open local_height_condition_28


section Value
variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

private theorem val_eq_hom_of_mem {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  unfold FieldValuedPoint.val
  simp only [ha, ↓reduceDIte]

private theorem place_val_zero : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z z.A.zero_mem]
  exact map_zero z.φ

private theorem has_value_at_add {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hc, val_eq_hom_of_mem z (z.A.add_mem ha hc)]
  exact map_add z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem residue_congr_mul {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hc, val_eq_hom_of_mem z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem val_100 : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z z.A.one_mem]
  exact map_one z.φ

private theorem has_value_at_prod {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have h1 : ((∏ i, (⟨f i, hf i⟩ : z.A) : z.A) : K) = ∏ i, f i := by simp
  rw [← h1, val_eq_hom_of_mem z (SetLike.coe_mem _), Subtype.coe_eta, map_prod]
  exact Finset.prod_congr rfl fun i _ => (val_eq_hom_of_mem z (hf i)).symm

end Value

section Norms
variable (hL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F)
include hL

private theorem norm_prod_1 {ι : Type} [Fintype ι] (f : ι → F) : w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h1 : w.norm 1 = 1 := by
    have h := ((hL F).1 w 1 1).1
    rw [one_mul] at h
    exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  let φ : F →* ℝ := { toFun := w.norm, map_one' := h1, map_mul' := fun x y => ((hL F).1 w x y).1 }
  exact map_prod φ f Finset.univ

private theorem place_bound_mono_of_dvd_1 {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w N 1).1) ((hL F).2.1 w ⟨m, hm0⟩ 1).1

end Norms

private theorem factorial_pow_dvd_factorial_mul (g k : ℕ) : g.factorial ^ k ∣ (k * g).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem jacobian_mul_prod_eq_det (P : Pair) (u : Fin P.n → P.K) (hu : ∀ i, u i ≠ 0) :
    P.der_117 u * ∏ i, u i = exists_section_derivative_matrix P.aev_100 u := by
  have h : (Matrix.of fun i j => P.aev_100 j (u i)) = Matrix.of fun i j => u i * (P.aev_100 j (u i) / u i) := by
    ext i j
    simp [mul_div_cancel₀ _ (hu i)]
  have h' := Matrix.det_mul_column u (Matrix.of fun i j => P.aev_100 j (u i) / u i)
  simp only [Matrix.of_apply] at h'
  rw [exists_section_derivative_matrix, h, h', Pair.der_117, mul_comm]

theorem local_height_estimate_2 : local_height_condition_28 := by
  intro hL G G' hG hS hT g P T s t b hP hD hs ht hb hO F _ _ z w hz noe_100
  obtain ⟨h_loc_6618, h_ne_zero_193, hsum, hbs, polynomial_criterion_of_level_bounds, h_loc_20222⟩ := large_degree_power_bounds hG hS hP hD hs ht hb
  set g₁ := G^[3] g
  have h_le_5533 : g ≤ g₁ := hG.1.le_iterate_of_growth 3 g
  have h_le_5576 : G g₁ ≤ G' g := by omega
  have hgen : point_complexity_bound (G g₁) (reconstruction_field P T hP.2.1).y z := fun f hf =>
    hz f ((show Alg_102 (G g₁) (P.x ∘ T) f from hf).elim fun H hH =>
      ⟨H, hH.1, ⟨hH.2.1.1.trans h_le_5576, hH.2.1.2.trans (Nat.pow_le_pow_right (by norm_num) h_le_5576)⟩, hH.2.2⟩)
  have h_le_8563 : ∀ j, w.norm (z.val (t j)) ≤ w.bound (counting_profile_condition_factorial g₁) := fun j =>
    (noe_100 j).trans (place_bound_mono_of_dvd_1 hL w (by simpa [counting_profile_condition_factorial] using Nat.factorial_dvd_factorial h_le_5533))
  obtain ⟨I, hI⟩ := hT (reconstruction_field P T hP.2.1) g₁ (Fin s) (Fin P.n → Fin s) t _ h_loc_6618 h_ne_zero_193 hO F z w hgen h_le_8563
  set J := exists_section_derivative_matrix P.aev_100 (t ∘ I) with blo_104
  set y : Fin P.n → F := fun i => z.val (t (I i))
  have level_ne_one := (hL F).1 w
  have exc_100 := (hL F).2.1 w
  have h_loc_5200 : b ∈ z.A := hz b hbs
  have htA : ∀ j, t j ∈ z.A := fun j => hz _ (polynomial_criterion_of_level_bounds j)
  have hme_112 : J ∈ z.A := hz _ (h_loc_20222 I ∅).2.1
  have h_loc_21236 : 1 ≤ w.bound (counting_profile_condition_factorial (G g₁)) * w.norm (z.val b * z.val J) := by
    rw [← residue_congr_mul z h_loc_5200 hme_112]
    exact hI
  have h_ne_zero_189 : z.val b * z.val J ≠ 0 := fun h0 => by
    rw [h0, ((level_ne_one 0 0).2.2.2.1).2 rfl, mul_zero] at h_loc_21236
    exact absurd h_loc_21236 (by norm_num)
  have hzJ : z.val J ≠ 0 := right_ne_zero_of_mul h_ne_zero_189
  have h_loc_16021 : J ≠ 0 := fun h0 => hzJ (by rw [h0, place_val_zero])
  have exc_101 : ∀ i, t (I i) ≠ 0 := fun i h0 => h_loc_16021 (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  have h_le_7367 : P.der_117 (t ∘ I) ∈ z.A := by
    have h := (h_loc_20222 I ∅).2.2
    have he : shift t I ∅ = t ∘ I := funext fun i => by simp [shift]
    rw [he] at h
    exact hz _ h
  have hy0 : ∀ i, y i ≠ 0 := by
    have height_bound_prod : z.val J = z.val (P.der_117 (t ∘ I)) * ∏ i, y i := by
      have h_mem_2162 : (∏ i, (t ∘ I) i) ∈ z.A := z.A.prod_mem fun i _ => htA (I i)
      rw [blo_104, ← jacobian_mul_prod_eq_det P (t ∘ I) exc_101, residue_congr_mul z h_le_7367 h_mem_2162,
        has_value_at_prod z (t ∘ I) fun i => htA _]
      rfl
    have h := hzJ
    rw [height_bound_prod] at h
    exact fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) i (Finset.mem_univ i)
  obtain ⟨S, hS1, hS2⟩ := exists_subset_shift_of_norm_le hL w y (z.val J) (z.val b) (counting_profile_condition_factorial g) (counting_profile_condition_factorial (G g₁))
    (fun i => noe_100 (I i)) hy0 h_loc_21236
  set u := shift t I S with hu
  have h_le_5357 : ∀ i, u i ∈ z.A := fun i => hz _ ((h_loc_20222 I S).1 i)
  have com_102 : ∀ i, z.val (u i) = if i ∈ S then 1 + y i else y i := by
    intro i
    simp only [hu, shift]
    split_ifs
    · rw [has_value_at_add z z.A.one_mem (htA _), val_100]
    · rfl
  have hu0 : ∀ i, u i ≠ 0 := by
    intro i h0
    have h := com_102 i
    rw [h0, place_val_zero] at h
    split_ifs at h with hi
    · exact hS1 i hi h.symm
    · exact hy0 i h.symm
  have h_loc_2086 : exists_section_derivative_matrix P.aev_100 u = J := by
    rw [blo_104, exists_section_derivative_matrix, exists_section_derivative_matrix]
    congr 1
    ext i j
    simp only [Matrix.of_apply, hu, shift, Function.comp_apply]
    split_ifs <;> simp
  have hlo_102 : P.der_117 u * ∏ i, u i = J := (jacobian_mul_prod_eq_det P u hu0).trans h_loc_2086
  have hle_124 : P.der_117 u ≠ 0 := fun h0 => h_loc_16021 (by rw [← hlo_102, h0, zero_mul])
  have h_mem_1284 : P.der_117 u ∈ z.A := hz _ (h_loc_20222 I S).2.2
  have hzu : ∏ i, z.val (u i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
    rw [com_102 i]
    split_ifs with hi
    · exact hS1 i hi
    · exact hy0 i
  have h_loc_13440 : z.val (P.der_117 u) = z.val J / ∏ i, z.val (u i) := by
    rw [eq_div_iff hzu, ← has_value_at_prod z _ h_le_5357, ← residue_congr_mul z h_mem_1284 (z.A.prod_mem fun i _ => h_le_5357 i), hlo_102]
  have hnorm : w.norm (z.val (P.der_117 u)) =
      w.norm (z.val J) / ∏ i, w.norm (if i ∈ S then 1 + y i else y i) := by
    rw [h_loc_13440, div_eq_mul_inv, (level_ne_one _ _).1, (level_ne_one _ 0).2.1, norm_prod_1 hL w, ← div_eq_mul_inv]
    simp only [com_102]
  have h_loc_11709 : local_height_1 w (z.val ∘ u) = local_height_1 w fun i => if i ∈ S then 1 + y i else y i := by
    congr 1
    exact funext com_102
  have hdvd : ((counting_profile_condition_factorial g ^ (P.n + 1) * counting_profile_condition_factorial (G g₁) : ℕ+) : ℕ) ∣ (counting_profile_condition_factorial (G' g) : ℕ) := by
    rw [PNat.mul_coe, PNat.pow_coe]
    simp only [counting_profile_condition_factorial, PNat.mk_coe]
    refine (mul_dvd_mul_right (factorial_pow_dvd_factorial_mul g (P.n + 1)) _).trans
      ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial ?_))
    linarith
  have hB : Real.log (w.bound (counting_profile_condition_factorial g ^ (P.n + 1) * counting_profile_condition_factorial (G g₁))) ≤
      Real.log (w.bound (counting_profile_condition_factorial (G' g))) :=
    Real.log_le_log (zero_lt_one.trans_le (exc_100 _ 1).1) (place_bound_mono_of_dvd_1 hL w hdvd)
  refine ⟨u, (h_loc_20222 I S).1, hle_124, ?_⟩
  rw [hnorm, h_loc_11709]
  linarith

end w_arith.MonotoneChainCompleteness
