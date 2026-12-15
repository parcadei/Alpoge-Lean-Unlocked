module
public import P.PrimeFamilyCompatibility_M64160

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
open Finset
open scoped Pointwise Classical

private theorem subset_sums_one {F : Type} [AddCommMonoid F] (A : Finset F) : A ⊆ sums_1 1 A := by
  intro a ha
  refine mem_image.mpr ⟨fun _ => a, Fintype.mem_piFinset.mpr fun _ => ha, by simp⟩

private theorem subset_prods_one {F : Type} [CommMonoid F] (A : Finset F) : A ⊆ prods_1 1 A := by
  intro a ha
  refine mem_image.mpr ⟨fun _ => a, Fintype.mem_piFinset.mpr fun _ => ha, by simp⟩

private theorem add_sums_subset_succ {F : Type} [AddCommMonoid F] (A : Finset F) (j : ℕ) :
    A + sums_1 j A ⊆ sums_1 (j + 1) A := by
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨Fin.cons a x, Fintype.mem_piFinset.mpr fun i => ?_, Fin.sum_cons a x⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using ha
  · simpa using Fintype.mem_piFinset.mp hx i

private theorem mul_prods_subset_succ {F : Type} [CommMonoid F] (A : Finset F) (j : ℕ) :
    A * prods_1 j A ⊆ prods_1 (j + 1) A := by
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨Fin.cons a x, Fintype.mem_piFinset.mpr fun i => ?_, Fin.prod_cons a x⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using ha
  · simpa using Fintype.mem_piFinset.mp hx i

private theorem card_sums_le_pow {F : Type} [AddCommMonoid F] (A : Finset F) (j : ℕ) : #(sums_1 j A) ≤ #A ^ j :=
  card_image_le.trans (by simp)

private theorem card_prods_le_pow {F : Type} [CommMonoid F] (A : Finset F) (j : ℕ) : #(prods_1 j A) ≤ #A ^ j :=
  card_image_le.trans (by simp)

private theorem iterated_sums_nonempty {F : Type} [AddCommMonoid F] {A : Finset F} (hA : A.Nonempty) (j : ℕ) :
    (sums_1 j A).Nonempty :=
  (Fintype.piFinset_nonempty.mpr fun _ => hA).image _

private theorem prods_nonempty {F : Type} [CommMonoid F] {A : Finset F} (hA : A.Nonempty) (j : ℕ) :
    (prods_1 j A).Nonempty :=
  (Fintype.piFinset_nonempty.mpr fun _ => hA).image _

private theorem sums_mono {F : Type} [AddCommMonoid F] {A B : Finset F} (hAB : A ⊆ B) (h : ℕ) :
    sums_1 h A ⊆ sums_1 h B :=
  image_subset_image (Fintype.piFinset_subset _ _ fun _ => hAB)

private theorem prods_mono {F : Type} [CommMonoid F] {A B : Finset F} (hAB : A ⊆ B) (h : ℕ) :
    prods_1 h A ⊆ prods_1 h B :=
  image_subset_image (Fintype.piFinset_subset _ _ fun _ => hAB)

private theorem zero_not_mem_prods {F : Type} [Field F] {A : Finset F} (hA : (0 : F) ∉ A) (j : ℕ) :
    (0 : F) ∉ prods_1 j A := by
  intro h0
  obtain ⟨x, hx, hx0⟩ := mem_image.mp h0
  refine prod_ne_zero_iff.mpr (fun i _ hi => hA ?_) hx0
  simpa [hi] using Fintype.mem_piFinset.mp hx i

private theorem pow_le_of_iterated_growth {n δ : ℝ} (hn : 0 < n) (f : ℕ → ℝ) (h1 : n ≤ f 1) {h : ℕ}
    (exists_square_parameter_configuration : ∀ j, 1 ≤ j → j < h → n ^ (1 - δ) * f j < f (j + 1)) :
    ∀ j, 1 ≤ j → j ≤ h → n ^ ((j : ℝ) - δ * ((j : ℝ) - 1)) ≤ f j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; simpa using h1
  | succ j hj ih =>
    intro h_loc_23651
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((j + 1 : ℕ) : ℝ) - δ * (((j + 1 : ℕ) : ℝ) - 1) = (1 - δ) + ((j : ℝ) - δ * ((j : ℝ) - 1)) := by
      push_cast; ring
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, Real.rpow_add hn]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.rpow_nonneg hn.le _)).trans
      (exists_square_parameter_configuration j hj (by omega)).le

private theorem exists_small_growth_step_1 {n ε : ℝ} (hn : 1 ≤ n) (hε : 0 ≤ ε) (f : ℕ → ℝ) (h1 : n ≤ f 1) {h : ℕ}
    (hh : 1 ≤ h) (hlt : f h < n ^ ((h : ℝ) - ε)) :
    ∃ j, 1 ≤ j ∧ j < h ∧ f (j + 1) ≤ n ^ (1 - ε / h) * f j := by
  by_contra hcon
  push Not at hcon
  have hfh := pow_le_of_iterated_growth (δ := ε / h) (by linarith) f h1 hcon h hh le_rfl
  have h_le_1161 : (0 : ℝ) < h := by exact_mod_cast hh
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (h : ℝ) - ε ≤ (h : ℝ) - ε / h * ((h : ℝ) - 1) := by
    have : ε / h * ((h : ℝ) - 1) = ε - ε / h := by field_simp
    rw [this]
    linarith [div_nonneg hε h_le_1161.le]
  exact absurd (hlt.trans_le ((Real.rpow_le_rpow_of_exponent_le hn parabolic_lie_automorphism_exp_of_nilpotent_ad).trans hfh)) (lt_irrefl _)

private theorem iterated_sum_product_growth {h d N₀ : ℕ} {ε : ℝ} (hh : 2 ≤ h) (hε : 0 < ε)
    (hN₀ : ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
        #A ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
        (#A * #B : ℝ) * (N : ℝ) ^ (-(ε / h / h)) < #(A + B) ∨
          (#A * #C : ℝ) * (N : ℝ) ^ (-(ε / h / h)) < #(A * C))
    (F : Type) [Field F] [NumberField F] (hd : Module.finrank ℚ F ≤ d) (A : Finset F) (hA : A.Nonempty)
    (h0 : (0 : F) ∉ A) (hN : N₀ ≤ #A) :
    (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(sums_1 h A) : ℝ) (#(prods_1 h A) : ℝ) := by
  have hn1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
  have form_nonneg_of_mem : (0 : ℝ) < #A := by linarith
  by_contra hlt
  obtain ⟨hs, hp⟩ := max_lt_iff.mp (not_le.mp hlt)
  obtain ⟨j, hj1, h_loc_23651, hjs⟩ := exists_small_growth_step_1 hn1 hε.le (fun j => (#(sums_1 j A) : ℝ))
    (by exact_mod_cast card_le_card (subset_sums_one A)) (by omega) hs
  obtain ⟨k, val_151, h_loc_10353, hkp⟩ := exists_small_growth_step_1 hn1 hε.le (fun j => (#(prods_1 j A) : ℝ))
    (by exact_mod_cast card_le_card (subset_prods_one A)) (by omega) hp
  have ten_101 : #A ≤ #A ^ h := Nat.le_self_pow (by omega) _
  have key := hN₀ F hd A (sums_1 j A) (prods_1 k A) (#A ^ h) hA (iterated_sums_nonempty hA j) (prods_nonempty hA k) h0
    (zero_not_mem_prods h0 k) ten_101 ((card_sums_le_pow A j).trans (Nat.pow_le_pow_right hA.card_pos h_loc_23651.le))
    ((card_prods_le_pow A k).trans (Nat.pow_le_pow_right hA.card_pos h_loc_10353.le)) (hN.trans ten_101)
  have hN : ((#A ^ h : ℕ) : ℝ) ^ (-(ε / h / h)) = (#A : ℝ) ^ (-(ε / h)) := by
    have log_height_linear_family : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul form_nonneg_of_mem.le]
    congr 1
    field_simp
  have exists_square_parameter_configuration : (#A : ℝ) ^ (1 - ε / h) = #A * (#A : ℝ) ^ (-(ε / h)) := by
    rw [sub_eq_add_neg, Real.rpow_add form_nonneg_of_mem, Real.rpow_one]
  rw [hN] at key
  rcases key with key | key
  · have hsub : (#(A + sums_1 j A) : ℝ) ≤ #(sums_1 (j + 1) A) := by
      exact_mod_cast card_le_card (add_sums_subset_succ A j)
    have : (#(sums_1 (j + 1) A) : ℝ) ≤ #A * #(sums_1 j A) * (#A : ℝ) ^ (-(ε / h)) := by
      rw [exists_square_parameter_configuration] at hjs
      linarith
    linarith
  · have hsub : (#(A * prods_1 k A) : ℝ) ≤ #(prods_1 (k + 1) A) := by
      exact_mod_cast card_le_card (mul_prods_subset_succ A k)
    have : (#(prods_1 (k + 1) A) : ℝ) ≤ #A * #(prods_1 k A) * (#A : ℝ) ^ (-(ε / h)) := by
      rw [exists_square_parameter_configuration] at hkp
      linarith
    linarith

theorem valued_intermediate_field_condition_holds_2 : pair_of_inter_by_repetition := by
  intro N₀ h_le_7843 hSP h d n hh F _ _ hd A hA
  set ε : ℝ := 1 / ((n : ℝ) + 1) with h_arg_3884
  obtain ⟨ε', h_arg_2527⟩ : ∃ ε', ε' = ε := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [h_arg_2527, h_arg_3884]; positivity
  have h_loc_3309 : ε' ≤ 1 := by
    rw [h_arg_2527, h_arg_3884, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h_le_5960 : ε' ≤ ε := h_arg_2527.le
  set n' := h ^ 2 * (n + 1) - 1 with hn'
  have h_loc_24530 : n' + 1 = h ^ 2 * (n + 1) := Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by omega) 2) (Nat.succ_pos n))
  have hη : ε' / h / h = 1 / ((n' : ℝ) + 1) := by
    have hc : ((n' : ℝ) + 1) = (h : ℝ) ^ 2 * ((n : ℝ) + 1) := by exact_mod_cast h_loc_24530
    have log_height_linear_family : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    rw [hc, h_arg_2527, h_arg_3884]; field_simp
  set M : ℕ := N₀ d n' with h_arg_5284
  have hN₀ : ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
        #A ≤ N → #B ≤ N → #C ≤ N → M ≤ N →
        (#A * #B : ℝ) * (N : ℝ) ^ (-(ε' / h / h)) < #(A + B) ∨
          (#A * #C : ℝ) * (N : ℝ) ^ (-(ε' / h / h)) < #(A * C) := by
    rw [hη]; exact hSP d n'
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast h_le_7843 d n'
  have first_period_eq : (M : ℝ) ≠ 0 := by linarith
  have key : 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(sums_1 h A) : ℝ) (#(prods_1 h A) : ℝ) := by
    have hA1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
    have h_le_1802 : (2 : ℝ) ≤ h := by exact_mod_cast hh
    have hcard : #A ≤ #(A.erase 0) + 1 := by
      have := pred_card_le_card_erase (s := A) (a := (0 : F))
      omega
    have hmax : (1 : ℝ) ≤ max (#(sums_1 h A) : ℝ) (#(prods_1 h A) : ℝ) :=
      le_max_of_le_left (by exact_mod_cast (iterated_sums_nonempty hA h).card_pos)
    rcases lt_or_ge #(A.erase 0) M with h_loc_18716 | h_loc_16619
    · have h_mem_1466 : (#A : ℝ) ≤ M := by exact_mod_cast (by omega : #A ≤ M)
      have hrp : (#A : ℝ) ^ ((h : ℝ)     - ε) ≤ (M : ℝ) ^ h := by
        refine (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith : (h : ℝ) - ε ≤ h)).trans ?_
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) h_mem_1466 h
      calc 1 / (2 ^ h * (M : ℝ) ^ h)     * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ 1 / (2 ^ h * (M : ℝ) ^ h)    * (M : ℝ) ^ h := by gcongr
        _ = 1 / 2 ^ h := by field_simp
        _ ≤ 1 := by rw [div_le_one (by   positivity)]; exact one_le_pow₀ (by norm_num)
        _ ≤ _ := hmax
    · have h_le_4288 : 1 ≤ #(A.erase 0) := (h_le_7843 d n').trans h_loc_16619
      have hA' : (A.erase 0).Nonempty := card_pos.mp h_le_4288
      have key := iterated_sum_product_growth hh hε' hN₀ F hd (A.erase 0) hA' (notMem_erase 0 A)
        h_loc_16619
      have hmono : max (#(sums_1 h (A.erase 0)) : ℝ) (#(prods_1 h (A.erase 0)) : ℝ) ≤
          max (#(sums_1 h A) : ℝ) (#(prods_1 h A) : ℝ) :=
        max_le_max (by exact_mod_cast card_le_card (sums_mono (erase_subset 0 A) h))
          (by exact_mod_cast card_le_card (prods_mono (erase_subset 0 A) h))
      have h2 : (#A : ℝ) ≤ 2 * #(A.erase 0) := by exact_mod_cast (by omega : #A ≤ 2 * #(A.erase 0))
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : 0 ≤ (h : ℝ) - ε' := by linarith
      have hA2 : (#A : ℝ) ^ ((h : ℝ) - ε') ≤ 2 ^ h * (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') := by
        refine (Real.rpow_le_rpow (by positivity) h2 parabolic_lie_automorphism_exp_of_nilpotent_ad).trans ?_
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        gcongr
        calc (2 : ℝ) ^ ((h : ℝ) - ε') ≤ 2 ^ (h : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 ^ h := Real.rpow_natCast 2 h
      calc 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε') := by
            gcongr
        _ ≤ 1 / (2 ^ h * (M : ℝ) ^ h) * (2 ^ h * (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε')) := by gcongr
        _ = (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') / (M : ℝ) ^ h := by field_simp
        _ ≤ (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') :=
            div_le_self (by positivity) (one_le_pow₀ hM1)
        _ ≤ _ := key.trans hmono
  have hc : (0 : ℝ) < 2 ^ h * (M : ℝ) ^ h := mul_pos (pow_pos two_pos h) (pow_pos (by linarith) h)
  rw [one_div_mul_eq_div, div_le_iff₀ hc] at key
  push_cast
  rw [mul_pow]
  linarith

end Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
