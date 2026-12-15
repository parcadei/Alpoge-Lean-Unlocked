module
public import P.PolynomialCutoff_M19553
public import Mathlib.Analysis.Real.Pi.Bounds
public import P.SiegelTransformActionLaws_M48005

namespace w_arith.AbelianHeights_1

open Matrix Filter Topology

private lemma abs_int_cast_le_sq_2 (n : ℤ) : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h
    nlinarith [sq_abs (n : ℝ)]

private lemma diagonal_sum_lower_bound {g : ℕ} {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (Y : Matrix (Fin g) (Fin g) ℝ) (hY : ∀ i j, c * |Y i j| ≤ min (Y i i) (Y j j))
    (x ρ : Fin g → ℝ) (hρ : ∀ j, |ρ j| ≤ 1 / (2 * κ)) :
    -((g : ℝ) * ∑ i, Y i i * |x i|) ≤ c * κ * (x ⬝ᵥ Y *ᵥ ρ + ρ ⬝ᵥ Y *ᵥ x) := by
  have h_le_2443 : ∀ j, κ * |ρ j| ≤ 1 / 2 := fun j => by
    have h := mul_le_mul_of_nonneg_left (hρ j) hκ.le
    rwa [show κ * (1 / (2 * κ)) = 1 / 2 by field_simp] at h
  have h_loc_24255 : 0 ≤ c * κ := by positivity
  have h_loc_5629 : ∀ i j, -(Y i i * |x i| / 2 + Y j j * |x j| / 2) ≤
      c * κ * (x i * (Y i j * ρ j) + ρ i * (Y i j * x j)) := by
    intro i j
    have h1 := (le_min_iff.mp (hY i j)).1
    have h2 := (le_min_iff.mp (hY i j)).2
    have h_le_3682 : 0 ≤ Y i i := le_trans (by positivity) h1
    have h_le_5129 : 0 ≤ Y j j := le_trans (by positivity) h2
    have a1 : c * κ * |x i * (Y i j * ρ j)| ≤ Y i i * |x i| / 2 := by
      rw [abs_mul, abs_mul]
      calc c * κ * (|x i| * (|Y i j| * |ρ j|)) = |x i| * (c * |Y i j|) * (κ * |ρ j|) := by ring
        _ ≤ |x i| * Y i i * (1 / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (h_le_2443 j) (by positivity)
            (mul_nonneg (abs_nonneg _) h_le_3682)
        _ = Y i i * |x i| / 2 := by ring
    have a2 : c * κ * |ρ i * (Y i j * x j)| ≤ Y j j * |x j| / 2 := by
      rw [abs_mul, abs_mul]
      calc c * κ * (|ρ i| * (|Y i j| * |x j|)) = |x j| * (c * |Y i j|) * (κ * |ρ i|) := by ring
        _ ≤ |x j| * Y j j * (1 / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (h_le_2443 i) (by positivity)
            (mul_nonneg (abs_nonneg _) h_le_5129)
        _ = Y j j * |x j| / 2 := by ring
    have evr_100 := mul_le_mul_of_nonneg_left (neg_abs_le (x i * (Y i j * ρ j))) h_loc_24255
    have blm_100 := mul_le_mul_of_nonneg_left (neg_abs_le (ρ i * (Y i j * x j))) h_loc_24255
    rw [mul_add]
    linarith
  have hsum : c * κ * (x ⬝ᵥ Y *ᵥ ρ + ρ ⬝ᵥ Y *ᵥ x) =
      ∑ i, ∑ j, c * κ * (x i * (Y i j * ρ j) + ρ i * (Y i j * x j)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hrhs : ∑ i : Fin g, ∑ j : Fin g, (Y i i * |x i| / 2 + Y j j * |x j| / 2) =
      (g : ℝ) * ∑ i, Y i i * |x i| := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
    ring
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_loc_5629 i j
  simp only [Finset.sum_neg_distrib] at h
  rw [hsum, ← hrhs]
  exact h

private lemma quadratic_shift_bound {g : ℕ} {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hL : (g : ℝ) ≤ c ^ 2 * κ) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : period_matrix_bound_2 c τ)
    (ρ : Fin g → ℝ) (hρ : ∀ j, |ρ j| ≤ 1 / (2 * κ)) (d : Fin g → ℤ) :
    κ * (ρ ⬝ᵥ τ.map Complex.im *ᵥ ρ) + (c ^ 2 * κ - g) * ∑ i, ((d i).natAbs : ℝ) ≤
      κ * ((fun j => (d j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d j : ℝ) + ρ j) := by
  obtain ⟨hdiag, hoff, complex_function_pairing, -⟩ := hτ
  set Y := τ.map Complex.im with h_loc_21456
  set x : Fin g → ℝ := fun j => (d j : ℝ) with hx
  have h_le_2369 : ∀ i, c ≤ Y i i := fun i => by simpa [h_loc_21456] using hdiag i
  have h_le_197 : ∀ i j, c * |Y i j| ≤ min (Y i i) (Y j j) := fun i j => by
    simpa [h_loc_21456] using hoff i j
  have hQ : c * ∑ i, Y i i * x i ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by simpa [h_loc_21456] using complex_function_pairing x
  have h_loc_4251 := diagonal_sum_lower_bound hc hκ Y h_le_197 x ρ hρ
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (fun j => (d j : ℝ) + ρ j) ⬝ᵥ Y *ᵥ (fun j => (d j : ℝ) + ρ j) =
      x ⬝ᵥ Y *ᵥ x + (x ⬝ᵥ Y *ᵥ ρ + ρ ⬝ᵥ Y *ᵥ x) + ρ ⬝ᵥ Y *ᵥ ρ := by
    have h_lt_1343 : (fun j => (d j : ℝ) + ρ j) = x + ρ := rfl
    rw [h_lt_1343, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    ring
  have hA : ∑ i, Y i i * |x i| ≤ ∑ i, Y i i * x i ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (abs_int_cast_le_sq_2 (d i)) (hc.le.trans (h_le_2369 i))
  have hN : c * ∑ i, ((d i).natAbs : ℝ) ≤ ∑ i, Y i i * |x i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : ((d i).natAbs : ℝ) = |x i| := by simp [hx, Nat.cast_natAbs, Int.cast_abs]
    rw [hi]
    exact mul_le_mul_of_nonneg_right (h_le_2369 i) (abs_nonneg _)
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  have h_loc_24255 : 0 ≤ c * κ := by positivity
  have e1 := mul_le_mul_of_nonneg_left hQ h_loc_24255
  have e2 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ c ^ 2 * κ)
  have spe_100 := mul_le_mul_of_nonneg_left hN (sub_nonneg.mpr hL)
  have h1 : c * ((c ^ 2 * κ - g) * ∑ i, ((d i).natAbs : ℝ)) ≤
      c * (κ * (x ⬝ᵥ Y *ᵥ x + (x ⬝ᵥ Y *ᵥ ρ + ρ ⬝ᵥ Y *ᵥ x))) := by
    linarith
  have h2 := le_of_mul_le_mul_left h1 hc
  linarith

private lemma summable_and_tsum_geometric_nat_abs {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℤ => r ^ n.natAbs) ((1 + r) / (1 - r)) := by
  have e1 : (fun n : ℕ => r ^ ((n : ℤ).natAbs)) = fun n => r ^ n :=
    funext fun n => by rw [Int.natAbs_natCast]
  have e2 : (fun n : ℕ => r ^ ((-((n : ℤ) + 1)).natAbs)) = fun n => r * r ^ n :=
    funext fun n => by
      rw [Int.natAbs_neg, show ((n : ℤ) + 1).natAbs = n + 1 by omega, pow_succ']
  have ha : HasSum (fun n : ℕ => r ^ ((n : ℤ).natAbs)) (1 - r)⁻¹ := by
    rw [e1]
    exact hasSum_geometric_of_lt_one h0 h1
  have hb : HasSum (fun n : ℕ => r ^ ((-((n : ℤ) + 1)).natAbs)) (r * (1 - r)⁻¹) := by
    rw [e2]
    exact (hasSum_geometric_of_lt_one h0 h1).mul_left r
  have hsum : (1 + r) / (1 - r) = (1 - r)⁻¹ + r * (1 - r)⁻¹ := by
    rw [div_eq_mul_inv]
    ring
  rw [hsum]
  exact HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => r ^ n.natAbs) ha hb

private lemma geometric_lattice_sum_le {g : ℕ} {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1)
    (s : Finset (Fin g → ℤ)) :
    ∑ d ∈ s, ∏ i, r ^ (d i).natAbs ≤ ((1 + r) / (1 - r)) ^ g := by
  calc ∑ d ∈ s, ∏ i, r ^ (d i).natAbs
      ≤ ∑ d ∈ Fintype.piFinset fun i => s.image (· i), ∏ i, r ^ (d i).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun d hd => Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hd)
          fun _ _ _ => by positivity
    _ = ∏ i : Fin g, ∑ n ∈ s.image (· i), r ^ n.natAbs :=
        (Finset.prod_univ_sum (fun i => s.image (· i)) fun _ n => r ^ n.natAbs).symm
    _ ≤ ∏ _i : Fin g, (1 + r) / (1 - r) := by
        gcongr with i
        exact sum_le_hasSum _ (fun _ _ => by positivity) (summable_and_tsum_geometric_nat_abs h0 h1)
    _ = ((1 + r) / (1 - r)) ^ g := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma exponential_ratio_pow_lt_three_halves (g : ℕ) (L : ℝ) (hL : 3 * ((g : ℝ) + 1) ≤ L) :
    ((1 + Real.exp (-(Real.pi * L))) / (1 - Real.exp (-(Real.pi * L)))) ^ g < 3 / 2 := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h0 := Real.exp_pos (-(Real.pi * L))
  have h1 : Real.exp (-(Real.pi * L)) * (9 * ((g : ℝ) + 1) + 1) ≤ 1 := by
    have h2 : 9 * ((g : ℝ) + 1) + 1 ≤ Real.exp (Real.pi * L) := by
      nlinarith [Real.add_one_le_exp (Real.pi * L), Real.pi_gt_three]
    refine (mul_le_mul_of_nonneg_left h2 h0.le).trans (le_of_eq ?_)
    rw [← Real.exp_add]; simp
  generalize Real.exp (-(Real.pi * L)) = r at h0 h1 ⊢
  have h3 : 0 < 1 - r := by nlinarith
  have h4 : (1 + r) / (1 - r) ≤ Real.exp (2 / (9 * ((g : ℝ) + 1))) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_add_one (by positivity), div_le_div_iff₀ h3 (by positivity)]
    nlinarith
  refine (pow_le_pow_left₀ (by positivity) h4 g).trans_lt ?_
  rw [← Real.exp_nat_mul]
  have h5 : (g : ℝ) * (2 / (9 * ((g : ℝ) + 1))) ≤ 2 / 9 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine (Real.exp_le_exp.2 h5).trans_lt ?_
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_lt (by norm_num)

private lemma summable_and_tail_bound {g : ℕ} {r r₀ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hB : ((1 + r) / (1 - r)) ^ g < 3 / 2) (hr₀ : 0 < r₀) (F : (Fin g → ℤ) → ℝ)
    (hF0 : ∀ d, 0 ≤ F d) (hF : ∀ d, F d ≤ r₀ * ∏ i, r ^ (d i).natAbs) :
    Summable F ∧ 2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, F d.1 < r₀ := by
  have hG : Summable fun d : Fin g → ℤ => ∏ i, r ^ (d i).natAbs :=
    summable_of_sum_le (fun _ => by positivity) (geometric_lattice_sum_le hr0 hr1)
  refine ⟨Summable.of_nonneg_of_le hF0 hF (hG.mul_left r₀), ?_⟩
  have hB1 : 1 ≤ ((1 + r) / (1 - r)) ^ g :=
    one_le_pow₀ ((one_le_div (by linarith)).mpr (by linarith))
  have hfin : ∀ s : Finset {d : Fin g → ℤ // d ≠ 0},
      ∑ x ∈ s, ∏ i, r ^ (x.1 i).natAbs ≤ ((1 + r) / (1 - r)) ^ g - 1 := by
    intro s
    have h0 : (0 : Fin g → ℤ) ∉ s.map (Function.Embedding.subtype _) := by
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
      exact fun x _ hx => x.2 hx
    have h := geometric_lattice_sum_le hr0 hr1 (insert 0 (s.map (Function.Embedding.subtype _)))
    rw [Finset.sum_insert h0, Finset.sum_map] at h
    simp only [Pi.zero_apply, Int.natAbs_zero, pow_zero, Finset.prod_const_one,
      Function.Embedding.coe_subtype] at h
    linarith
  have hsub : ∑' d : {d : Fin g → ℤ // d ≠ 0}, F d.1 ≤ r₀ * (((1 + r) / (1 - r)) ^ g - 1) := by
    refine tsum_le_of_sum_le' (mul_nonneg hr₀.le (by linarith)) fun s => ?_
    calc ∑ x ∈ s, F x.1 ≤ ∑ x ∈ s, r₀ * ∏ i, r ^ (x.1 i).natAbs :=
          Finset.sum_le_sum fun x _ => hF x.1
      _ = r₀ * ∑ x ∈ s, ∏ i, r ^ (x.1 i).natAbs := (Finset.mul_sum _ _ _).symm
      _ ≤ r₀ * (((1 + r) / (1 - r)) ^ g - 1) := mul_le_mul_of_nonneg_left (hfin s) hr₀.le
  nlinarith

public theorem complex_matrix_quadratic_decay_bound :
    RealPolynomialCoordinates.shifted_gaussian_tail_cutoff fun g c => ((g : ℝ) + 3 * ((g : ℝ) + 1)) / c ^ 2 := by
  intro g c hc
  have h_loc_24468 := exponential_ratio_pow_lt_three_halves g
  have h_lt_952 : 0 < 3 * ((g : ℝ) + 1) := by positivity
  beta_reduce
  generalize 3 * ((g : ℝ) + 1) = L₀ at h_loc_24468 h_lt_952 ⊢
  intro τ _ h_loc_10644 κ h_mem_1116 ρ hρ
  have nor_101 : 0 < c ^ 2 := by positivity
  have h_loc_15014 : (g : ℝ) + L₀ ≤ c ^ 2 * κ := by
    have h := mul_le_mul_of_nonneg_left h_mem_1116 nor_101.le
    rwa [mul_div_cancel₀ _ nor_101.ne'] at h
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hκ : 0 < κ := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  have hL : L₀ ≤ c ^ 2 * κ - g := by linarith
  have hr1 : Real.exp (-(Real.pi * (c ^ 2 * κ - g))) < 1 :=
    Real.exp_zero ▸ Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  refine summable_and_tail_bound (Real.exp_pos _).le hr1 (h_loc_24468 _ hL) (Real.exp_pos _) _
    (fun _ => (Real.exp_pos _).le) fun d => ?_
  have key := quadratic_shift_bound hc hκ (by linarith) τ h_loc_10644 ρ hρ d
  have height_bound_prod : ∏ i, Real.exp (-(Real.pi * (c ^ 2 * κ - g))) ^ (d i).natAbs =
      Real.exp (-(Real.pi * (c ^ 2 * κ - g)) * ∑ i, ((d i).natAbs : ℝ)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [height_bound_prod, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [mul_le_mul_of_nonneg_left key Real.pi_pos.le]

end w_arith.AbelianHeights_1
