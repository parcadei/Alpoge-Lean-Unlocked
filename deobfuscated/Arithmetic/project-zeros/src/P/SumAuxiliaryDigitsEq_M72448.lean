module

public import P.FgAdjoinAndIsTranscendenceBasis_M97308

@[expose] public section

open Finset Filter Topology

namespace Ari_102

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {H θ acc J : ℝ}

private def filtered_sign_index (z : ℤ) (k : ℕ) : SignType := if z / 2 ^ k % 2 = 1 then 1 else 0

private theorem sum_auxiliary_digits_eq (z : ℤ) (a : ℕ) :
    ∑ k : Fin a, 2 ^ (k : ℕ) * (filtered_sign_index z k : ℤ) + 2 ^ a * (z / 2 ^ a) = z := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hd : (filtered_sign_index z a : ℤ) = z / 2 ^ a % 2 := by
      rcases Int.emod_two_eq_zero_or_one (z / 2 ^ a) with h | h <;> simp [filtered_sign_index, h]
    rw [Fin.sum_univ_castSucc, pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity)]
    simp only [Fin.val_castSucc, Fin.val_last, hd]
    linear_combination ih + 2 ^ a * Int.emod_add_mul_ediv (z / 2 ^ a) 2

private theorem exists_binary_transform_expansion (hT : Integral T) (A : ∀ v, X v → Y v → ℤ) (a : ℕ) (x : ∀ v, X v) :
    ∃ w : ℤ, map_sum_bilinear_columns (fun v x y => (A v x y : ℚ)) T x =
      ∑ k : V → Fin a, 2 ^ (∑ v, (k v : ℕ)) *
        signed_transform_bound (fun v x y => filtered_sign_index (A v x y) (k v)) T x + 2 ^ a * w := by
  choose n hn using hT
  have orbit_height : ∑ y, (∏ v, ∑ k : Fin a, 2 ^ (k : ℕ) * (filtered_sign_index (A v (x v) (y v)) k : ℤ)) * n y ≡
      ∑ y, (∏ v, A v (x v) (y v)) * n y [ZMOD 2 ^ a] :=
    Int.ModEq.sum fun y _ => (Int.ModEq.prod fun v _ => Int.modEq_iff_dvd.2
      ⟨A v (x v) (y v) / 2 ^ a, by linarith [sum_auxiliary_digits_eq (A v (x v) (y v)) a]⟩).mul_right _
  obtain ⟨w, hw⟩ := orbit_height.dvd
  refine ⟨w, ?_⟩
  have hc : ∀ z k, ((filtered_sign_index z k : ℤ) : ℚ) = (filtered_sign_index z k : ℚ) := fun z k => by
    unfold filtered_sign_index; split_ifs <;> simp
  have e := congrArg (Int.cast : ℤ → ℚ) hw
  push_cast [hc] at e
  simp only [signed_transform_bound, map_sum_bilinear_columns, hn, Fintype.prod_sum, sum_mul, mul_sum, prod_mul_distrib,
    prod_pow_eq_pow_sum, mul_assoc] at e ⊢
  rw [sum_comm] at e
  linarith

private theorem dyadic_expansion_int (z : ℤ) (a : ℕ) :
    (z : ℝ) / 2 ^ a =
      ∑ j : Fin a with filtered_sign_index z j.val = 1, (1 : ℝ) / 2 ^ (a - j.val) + (z / 2 ^ a : ℤ) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (sum_auxiliary_digits_eq z a)
  push_cast at h
  rw [← h, add_div, mul_div_cancel_left₀ _ (by positivity), sum_div, sum_filter]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have : (2 : ℝ) ^ a = 2 ^ (a - j) * 2 ^ (j : ℕ) := by rw [← pow_add, Nat.sub_add_cancel j.2.le]
  rcases Int.emod_two_eq_zero_or_one (z / 2 ^ (j : ℕ)) with h' | h' <;> simp [filtered_sign_index, h', this]
  field_simp

private theorem sum_filtered_digits (hT : Integral T) (A : ∀ v, X v → Y v → ℤ) (z : ℤ) (a : ℕ)
    (x : ∀ v, X v) :
    ∃ w : ℤ, (z : ℝ) / 2 ^ a * map_sum_bilinear_columns (fun v x y => (A v x y : ℚ)) T x =
      ∑ p : (V → Fin a) × Fin a with filtered_sign_index (z * 2 ^ ∑ v, (p.1 v : ℕ)) p.2 = 1,
        (signed_transform_bound (fun v x y => filtered_sign_index (A v x y) (p.1 v)) T x : ℝ) / 2 ^ (a - p.2) + w := by
  obtain ⟨w, hw⟩ := exists_binary_transform_expansion hT A a x
  choose s hs using fun k : V → Fin a =>
    (signed_transform_tensor_comparison (fun v x y => filtered_sign_index (A v x y) (k v)) T).finite_monomial_family_bound hT x
  have hd := fun k : V → Fin a => dyadic_expansion_int (z * 2 ^ ∑ v, (k v : ℕ)) a
  refine ⟨∑ k, (z * 2 ^ ∑ v, (k v : ℕ)) / 2 ^ a * s k + z * w, ?_⟩
  have e : (z : ℝ) / 2 ^ a * (∑ k : V → Fin a, 2 ^ (∑ v, (k v : ℕ)) * (s k : ℝ) + 2 ^ a * w) =
      ∑ k : V → Fin a, (z * 2 ^ (∑ v, (k v : ℕ)) / 2 ^ a) * (s k : ℝ) + z * w := by
    rw [mul_add, mul_sum]
    congr 1
    · exact sum_congr rfl fun k _ => by ring
    · field_simp
  push_cast at hd
  rw [hw]
  push_cast [hs]
  rw [e]
  simp only [hd, add_mul, sum_add_distrib, sum_mul, sum_filter, Fintype.sum_prod_type,
    one_div_mul_eq_div, ite_mul, zero_mul]
  ring

private theorem finite_approximation_of_dyadic_sum {κ : Type} (s : Finset κ) (A : κ → ∀ v, X v → Y v → SignType)
    (e : κ → ℕ) (W : (∀ v, X v) → ℤ)
    (h : ∀ x, |θ * S x - ∑ j ∈ s, (signed_transform_bound (A j) T x : ℝ) / 2 ^ e j - W x| ≤ acc) :
    finite_assignment_approximation θ acc #s S T := by
  refine ⟨fun j => A (s.equivFin.symm j), fun j => e (s.equivFin.symm j), W, fun x => ?_⟩
  have := h x
  rwa [← sum_coe_sort, ← Equiv.sum_comp s.equivFin.symm] at this

theorem weighted_law_comparison.finite_assignment_approximation_step (hT : Integral T) (h : weighted_law_comparison θ acc J H S T) (a : ℕ) :
    ∃ J₁ : ℕ, (J₁ : ℝ) ≤ J * a ^ (Fintype.card V + 1) ∧
      finite_assignment_approximation θ (acc + J * H ^ 2 / 2 ^ a) J₁ S T := by
  obtain ⟨ι, _, R, c, Z, blo_104, hR, hE⟩ := h
  simp only [rational_family_comparison, tensor_comparison] at hR
  choose hR' h_loc_1282 using hR
  choose q tan_101 h_mem_18 A hA using hR'
  choose w hw using fun i x => sum_filtered_digits hT (A i) ⌊c i / q i * 2 ^ a⌋ a x
  refine ⟨#(univ.sigma fun i => univ.filter fun p : (V → Fin a) × Fin a =>
      filtered_sign_index (⌊c i / q i * 2 ^ a⌋ * 2 ^ ∑ v, (p.1 v : ℕ)) p.2 = 1), ?_,
    finite_approximation_of_dyadic_sum _ (fun p v x y => filtered_sign_index (A p.1 v x y) (p.2.1 v)) (fun p => a - p.2.2)
      (fun x => Z x + ∑ i, w i x) fun x => ?_⟩
  · refine (Nat.cast_le.2 (card_le_univ _)).trans ?_
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      sum_const, card_univ, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, pow_succ]
    gcongr
  · rw [sum_sigma]
    have hw' := fun i => eq_sub_of_add_eq (hw i x).symm
    simp only [hw']
    have ht : ∀ i, |c i * R i x - ⌊c i / q i * 2 ^ a⌋ / 2 ^ a *
        (map_sum_bilinear_columns (fun v x y => (A i v x y : ℚ)) T x : ℝ)| ≤ H ^ 2 / 2 ^ a := by
      intro i
      have hq : (0 : ℝ) < q i := by exact_mod_cast tan_101 i
      rw [← hA i x, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast,
        show c i * R i x - ⌊c i / q i * 2 ^ a⌋ / 2 ^ a * (q i * R i x) =
          Int.fract (c i / q i * 2 ^ a) / 2 ^ a * q i * R i x by
            rw [Int.fract]; field_simp,
        abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos hq]
      calc _ ≤ 1 / 2 ^ a * H * H := by
            have : 0 ≤ H := hq.le.trans (h_mem_18 i)
            gcongr
            exacts [(Int.fract_lt_one _).le, h_mem_18 i, h_loc_1282 i x]
        _ = _ := by ring
    calc _ = |(θ * S x - ∑ i, c i * R i x - Z x) + ∑ i, (c i * R i x - ⌊c i / q i * 2 ^ a⌋ / 2 ^ a *
          (map_sum_bilinear_columns (fun v x y => (A i v x y : ℚ)) T x : ℝ))| := by
          congr 1; push_cast; simp only [sum_sub_distrib]; ring
      _ ≤ acc + ∑ _i : ι, H ^ 2 / 2 ^ a :=
          (abs_add_le _ _).trans (add_le_add (hE x) ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun i _ => ht i)))
      _ ≤ _ := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_div_assoc]
          gcongr

end Ari_102
