import Mathlib
import P.BoundedCoefficientFamily_M44476

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.G.NumberFieldHeights

open NumberField Polynomial Height Real

noncomputable section

variable {K : Type} [Field K] [NumberField K]

lemma infinite_place_int_cast (v : InfinitePlace K) (a : ℤ) : v (a : K) = |(a : ℝ)| := by
  rw [InfinitePlace.map_intCast, Int.norm_eq_abs]

lemma finite_place_nonarchimedean_1 (v : FinitePlace K) : IsNonarchimedean v.val := fun x y => v.add_le x y

lemma finite_place_int_cast_le_one_1 (v : FinitePlace K) (a : ℤ) : v (a : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v) (by simp) (by simp) (fun a => by simp) (fun x y => v.add_le x y)

lemma finprod_finite_places_eq_inv_pow (a : ℤ) (ha : a ≠ 0) :
    ∏ᶠ v : FinitePlace K, v (a : K) = (|(a : ℝ)| ^ Module.finrank ℚ K)⁻¹ := by
  have h := prod_abs_eq_one (K := K) (x := (a : K)) (by exact_mod_cast ha)
  have h2 : ∏ w : InfinitePlace K, w (a : K) ^ w.mult = |(a : ℝ)| ^ Module.finrank ℚ K := by
    simp_rw [infinite_place_int_cast]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  rw [h2] at h
  exact eq_inv_of_mul_eq_one_right h

lemma finprod_le_finprod_of_finite_support {α : Type} {f g : α → ℝ} (hf : ∀ a, 1 ≤ f a) (hfg : ∀ a, f a ≤ g a)
    (hg : Function.HasFiniteMulSupport g) : ∏ᶠ a, f a ≤ ∏ᶠ a, g a := by
  have hf' : Function.HasFiniteMulSupport f := by
    refine Set.Finite.subset hg ?_
    intro a ha
    simp only [Function.mem_mulSupport] at ha ⊢
    intro hga
    have h1 := hfg a
    rw [hga] at h1
    exact ha (le_antisymm h1 (hf a))
  exact finprod_le_finprod₀ hf' (fun a => zero_le_one.trans (hf a)) hg (fun a => hfg a)

lemma finite_mul_support_max_one (z : K) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => max 1 (v z)) := by
  by_cases hz : z = 0
  · subst hz
    simp only [map_zero, zero_le_one, max_eq_left]
    exact Function.hasFiniteMulSupport_one
  · exact Function.hasFiniteMulSupport_one.max (FinitePlace.hasFiniteMulSupport hz)

lemma finite_mul_support_inv_nat_cast (n : ℕ) (hn : 1 ≤ n) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => (v (n : K))⁻¹) := by
  have form_nonneg_of_mem : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact (FinitePlace.hasFiniteMulSupport form_nonneg_of_mem).inv

lemma one_le_extended_coordinate_sup {F : Type} [Field F] {ι : Type} [Fintype ι] (f : F → ℝ) (hf : f 1 = 1)
    (x : ι → F) : 1 ≤ ⨆ o, f (extend_coordinates_1 x o) :=
  Finite.le_ciSup_of_le none (by simp [extend_coordinates_1, hf])

lemma coordinate_le_extended_sup {F : Type} [Field F] {ι : Type} [Fintype ι] (f : F → ℝ) (x : ι → F) (i : ι) :
    f (x i) ≤ ⨆ o, f (extend_coordinates_1 x o) :=
  Finite.le_ciSup_of_le (some i) (le_of_eq rfl)

lemma extended_sup_le {F : Type} [Field F] {ι : Type} [Fintype ι] (f : F → ℝ) (hf : f 1 = 1)
    (x : ι → F) (B : ℝ) (hB : 1 ≤ B) (h : ∀ i, f (x i) ≤ B) : ⨆ o, f (extend_coordinates_1 x o) ≤ B := by
  refine ciSup_le ?_
  intro o
  cases o with
  | none => simpa [extend_coordinates_1, hf] using hB
  | some i => exact h i

lemma sup_extended_coordinates_eq_sup_max_one {F : Type} [Field F] {ι : Type} [Fintype ι] (f : F → ℝ) (hf : f 1 = 1)
    (x : ι → F) : (⨆ o, f (extend_coordinates_1 x o)) = ⨆ o, max 1 (f (extend_coordinates_1 x o)) := by
  apply le_antisymm
  · exact ciSup_mono (Finite.bddAbove_range _) (fun o => le_max_right _ _)
  · refine ciSup_le (fun o => max_le (one_le_extended_coordinate_sup f hf x) ?_)
    exact Finite.le_ciSup_of_le o le_rfl

lemma finite_support_extended_sup {ι : Type} [Fintype ι] (x : ι → K) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => ⨆ o, v (extend_coordinates_1 x o)) := by
  have e : (fun v : FinitePlace K => ⨆ o, v (extend_coordinates_1 x o)) =
      fun v : FinitePlace K => ⨆ o, max 1 (v (extend_coordinates_1 x o)) := by
    funext v
    exact sup_extended_coordinates_eq_sup_max_one (fun z => v z) (map_one v) x
  rw [e]
  exact Function.HasFiniteMulSupport.iSup (fun o => finite_mul_support_max_one (extend_coordinates_1 x o))

lemma extend_coordinates_ne_zero {F : Type} [Field F] {ι : Type} (x : ι → F) : extend_coordinates_1 x ≠ 0 := by
  intro h
  have := congrFun h none
  simp [extend_coordinates_1] at this

end

end residue_matrix_condition_6.G.NumberFieldHeights

namespace residue_matrix_condition_6.G.NumberFieldHeights

open NumberField Polynomial Height Real

noncomputable section

theorem sum_log_inverse_le_log_height (F : Type) [Field F] [NumberField F] (S : Finset (FinitePlace F)) (b : F) :
    ∑ w ∈ S, Real.log (w b)⁻¹ ≤ Height.logHeight₁ b := by
  classical
  by_cases hb : b = 0
  · subst hb
    simp
  rw [← logHeight₁_inv, NumberField.logHeight₁_eq]
  have hsupp : (Function.support fun v : FinitePlace F => log⁺ (v b⁻¹)).Finite := by
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport (inv_ne_zero hb)) ?_
    intro v wed_100
    simp only [Function.mem_support, Function.mem_mulSupport] at wed_100 ⊢
    intro h
    apply wed_100
    rw [h, posLog_one]
  have h1 : ∑ w ∈ S, Real.log (w b)⁻¹ ≤ ∑ w ∈ S ∪ hsupp.toFinset, log⁺ (w b⁻¹) := by
    calc ∑ w ∈ S, Real.log (w b)⁻¹ ≤ ∑ w ∈ S, log⁺ (w b⁻¹) := by
          apply Finset.sum_le_sum
          intro w _
          rw [map_inv₀, posLog_apply]
          exact le_max_right _ _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun _ _ _ => posLog_nonneg)
  have h2 : ∑ᶠ v : FinitePlace F, log⁺ (v b⁻¹) = ∑ w ∈ S ∪ hsupp.toFinset, log⁺ (w b⁻¹) := by
    apply finsum_eq_sum_of_support_subset
    intro v wed_100
    simp only [Finset.coe_union, Set.Finite.coe_toFinset]
    exact Or.inr wed_100
  have h3 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v b⁻¹) :=
    Finset.sum_nonneg (fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)
  linarith

theorem height_bound_of_place_estimates (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (y : ι → K) (l : K)
    (k m n : ℕ) (c : ℝ) (hn : 1 ≤ n) (hc : 1 ≤ c)
    (hfin : ∀ (v : FinitePlace K) (i : ι), v (y i) ≤ max 1 (v l) ^ k * ((v (n : K))⁻¹) ^ m)
    (hinf : ∀ (v : InfinitePlace K) (i : ι), v (y i) ≤ c * max 1 (v l) ^ k) :
    mulHeight (extend_coordinates_1 y) ≤
      c ^ Module.finrank ℚ K * mulHeight₁ l ^ k * (n : ℝ) ^ (Module.finrank ℚ K * m) := by
  set d := Module.finrank ℚ K with hd
  have form_nonneg_of_mem : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [NumberField.mulHeight_eq (extend_coordinates_ne_zero y), NumberField.mulHeight₁_eq]
  have hA : ∏ v : InfinitePlace K, (⨆ o, v (extend_coordinates_1 y o)) ^ v.mult ≤
      c ^ d * (∏ v : InfinitePlace K, max (v l) 1 ^ v.mult) ^ k := by
    calc ∏ v : InfinitePlace K, (⨆ o, v (extend_coordinates_1 y o)) ^ v.mult
        ≤ ∏ v : InfinitePlace K, (c * max (v l) 1 ^ k) ^ v.mult := by
          apply Finset.prod_le_prod₀
          · intro v _
            exact pow_nonneg ((zero_le_one).trans (one_le_extended_coordinate_sup (fun z => v z) (map_one v) y)) _
          · intro v _
            apply pow_le_pow_left₀ ((zero_le_one).trans (one_le_extended_coordinate_sup (fun z => v z) (map_one v) y))
            apply extended_sup_le (fun z => v z) (map_one v) y
            · exact one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (le_max_right _ _))
            · intro i
              rw [max_comm]
              exact hinf v i
      _ = c ^ d * (∏ v : InfinitePlace K, max (v l) 1 ^ v.mult) ^ k := by
          rw [← Finset.prod_pow]
          simp_rw [mul_pow, ← pow_mul]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          apply Finset.prod_congr rfl
          intro v _
          rw [mul_comm]
  have hfm : Function.HasFiniteMulSupport (fun v : FinitePlace K => max (v l) 1) := by
    simpa only [max_comm] using finite_mul_support_max_one (K := K) l
  have hg1 : Function.HasFiniteMulSupport (fun v : FinitePlace K => max (v l) 1 ^ k) := hfm.pow k
  have hg2 : Function.HasFiniteMulSupport (fun v : FinitePlace K => ((v (n : K))⁻¹) ^ m) :=
    (finite_mul_support_inv_nat_cast n hn).pow m
  have hP2 : ∏ᶠ v : FinitePlace K, ((v (n : K))⁻¹) ^ m = (n : ℝ) ^ (d * m) := by
    rw [← finprod_pow (finite_mul_support_inv_nat_cast n hn) m, finprod_inv_distrib]
    have h := finprod_finite_places_eq_inv_pow (K := K) (n : ℤ) (by exact_mod_cast (show n ≠ 0 by omega))
    simp only [Int.cast_natCast, Nat.abs_cast] at h
    rw [h, inv_inv, ← pow_mul]
  have hB : ∏ᶠ v : FinitePlace K, (⨆ o, v (extend_coordinates_1 y o)) ≤
      (∏ᶠ v : FinitePlace K, max (v l) 1) ^ k * (n : ℝ) ^ (d * m) := by
    calc ∏ᶠ v : FinitePlace K, (⨆ o, v (extend_coordinates_1 y o))
        ≤ ∏ᶠ v : FinitePlace K, (max (v l) 1 ^ k * ((v (n : K))⁻¹) ^ m) := by
          apply finprod_le_finprod_of_finite_support
          · intro v
            exact one_le_extended_coordinate_sup (fun z => v z) (map_one v) y
          · intro v
            apply extended_sup_le (fun z => v z) (map_one v) y
            · have h1 : 1 ≤ (v (n : K))⁻¹ := by
                have hp : 0 < v (n : K) := FinitePlace.pos_iff.mpr form_nonneg_of_mem
                have h2 := finite_place_int_cast_le_one_1 v (n : ℤ)
                rw [Int.cast_natCast] at h2
                exact (one_le_inv₀ hp).mpr h2
              exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_right _ _)) (one_le_pow₀ h1)
            · intro i
              rw [max_comm]
              exact hfin v i
          · exact hg1.mul hg2
      _ = (∏ᶠ v : FinitePlace K, max (v l) 1) ^ k * (n : ℝ) ^ (d * m) := by
          rw [finprod_mul_distrib hg1 hg2, hP2, ← finprod_pow hfm k]
  have hF0 : 0 ≤ ∏ᶠ v : FinitePlace K, (⨆ o, v (extend_coordinates_1 y o)) :=
    finprod_nonneg (fun v => (zero_le_one).trans (one_le_extended_coordinate_sup (fun z => v z) (map_one v) y))
  have analytic_geometry : 0 ≤ c ^ d * (∏ v : InfinitePlace K, max (v l) 1 ^ v.mult) ^ k := by
    have : 0 ≤ ∏ v : InfinitePlace K, max (v l) 1 ^ v.mult :=
      Finset.prod_nonneg (fun v _ => pow_nonneg ((zero_le_one).trans (le_max_right _ _)) _)
    have hc0 : 0 ≤ c := by linarith
    positivity
  calc (∏ v : InfinitePlace K, (⨆ o, v (extend_coordinates_1 y o)) ^ v.mult) * ∏ᶠ v : FinitePlace K, (⨆ o, v (extend_coordinates_1 y o))
      ≤ (c ^ d * (∏ v : InfinitePlace K, max (v l) 1 ^ v.mult) ^ k) *
          ((∏ᶠ v : FinitePlace K, max (v l) 1) ^ k * (n : ℝ) ^ (d * m)) :=
        mul_le_mul hA hB hF0 analytic_geometry
    _ = _ := by ring

end

end residue_matrix_condition_6.G.NumberFieldHeights

namespace residue_matrix_condition_6.G

open NumberField Height

theorem modular_finite_set_bound : residue_matrix_condition_6.G.finite_place_polynomial_condition_1 := fun F _ _ S b => NumberFieldHeights.sum_log_inverse_le_log_height F S b

theorem modular_matrix_family_theorem : residue_matrix_condition_6.G.polynomial_evaluation_height_condition := by
  intro K _ _ ι _ y l k m n c hn hc hfin hinf
  have h := NumberFieldHeights.height_bound_of_place_estimates K ι y l k m n c hn hc hfin hinf
  have hH := mulHeight₁_pos l
  have hc0 : 0 < c := by linarith
  have form_nonneg_of_mem : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Height.logHeight_eq_log_mulHeight, Height.logHeight₁_eq_log_mulHeight₁]
  have h2 := Real.log_le_log (mulHeight_pos _) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  exact h2.trans (le_of_eq (by ring))

end residue_matrix_condition_6.G

namespace residue_matrix_condition_6.G.NumberFieldHeights

open NumberField Polynomial Height Real

noncomputable section

variable {K : Type} [Field K]

lemma integral_mul_shift_bound (w : AbsoluteValue K ℝ) {ι : Type} (ξ : ι → K) (M : ℝ) (h1 : 1 ≤ M)
    (hle : ∀ i, w (ξ i) ≤ M) (G : MvPolynomial ι ℤ) (s : ι →₀ ℕ) (hs : s ∈ G.support) :
    w (∏ i ∈ s.support, ξ i ^ s i) ≤ M ^ G.totalDegree := by
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ i ∈ s.support, w (ξ i) ^ s i ≤ ∏ i ∈ s.support, M ^ s i :=
        Finset.prod_le_prod₀ (fun i _ => pow_nonneg (w.nonneg _) _)
          (fun i _ => pow_le_pow_left₀ (w.nonneg _) (hle i) _)
    _ = M ^ (∑ i ∈ s.support, s i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ M ^ G.totalDegree := pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hs)

lemma infinite_place_aeval_le (w : AbsoluteValue K ℝ) (hw : ∀ z : ℤ, w (z : K) ≤ |(z : ℝ)|) {ι : Type}
    (ξ : ι → K) (M : ℝ) (h1 : 1 ≤ M) (hle : ∀ i, w (ξ i) ≤ M) (G : MvPolynomial ι ℤ) :
    w (MvPolynomial.aeval ξ G) ≤ (coefficient_complexity G : ℝ) * M ^ G.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  calc w (∑ d ∈ G.support, algebraMap ℤ K (G.coeff d) * ∏ i ∈ d.support, ξ i ^ d i)
      ≤ ∑ d ∈ G.support, w (algebraMap ℤ K (G.coeff d) * ∏ i ∈ d.support, ξ i ^ d i) :=
        w.sum_le _ _
    _ ≤ ∑ d ∈ G.support, |((G.coeff d : ℤ) : ℝ)| * M ^ G.totalDegree := by
        apply Finset.sum_le_sum
        intro d hd
        rw [map_mul, eq_intCast]
        exact mul_le_mul (hw _) (integral_mul_shift_bound w ξ M h1 hle G d hd) (w.nonneg _) (abs_nonneg _)
    _ = (coefficient_complexity G : ℝ) * M ^ G.totalDegree := by
        rw [← Finset.sum_mul, coefficient_complexity, Nat.cast_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro d _
        rw [Nat.cast_natAbs, Int.cast_abs]

lemma finite_place_aeval_le (w : AbsoluteValue K ℝ) (hna : IsNonarchimedean w) (hw : ∀ z : ℤ, w (z : K) ≤ 1)
    {ι : Type} (ξ : ι → K) (M : ℝ) (h1 : 1 ≤ M) (hle : ∀ i, w (ξ i) ≤ M)
    (G : MvPolynomial ι ℤ) :
    w (MvPolynomial.aeval ξ G) ≤ M ^ G.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (hna.apply_sum_le).trans ?_
  refine Real.iSup_le (fun d => ?_) (pow_nonneg (zero_le_one.trans h1) _)
  rw [map_mul, eq_intCast]
  calc _ ≤ 1 * M ^ G.totalDegree :=
        mul_le_mul (hw _) (integral_mul_shift_bound w ξ M h1 hle G d d.2) (w.nonneg _) zero_le_one
    _ = _ := one_mul _

lemma one_le_coeff_norm_of_ne_zero {ι : Type} (G : MvPolynomial ι ℤ) (hG : G ≠ 0) : (1 : ℝ) ≤ coefficient_complexity G := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hG
  have hs' : s ∈ G.support := MvPolynomial.mem_support_iff.mpr hs
  have h : 1 ≤ coefficient_complexity G := by
    unfold coefficient_complexity
    exact le_trans (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hs))
      (Finset.single_le_sum (f := fun m => (G.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hs')
  exact_mod_cast h

theorem mul_height_eval_le_complexity_mul_height_pow (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι]
    (G : MvPolynomial ι ℤ) (ξ : ι → K) (hG : G ≠ 0) :
    mulHeight₁ (MvPolynomial.aeval ξ G) ≤
      (coefficient_complexity G : ℝ) ^ Module.finrank ℚ K * mulHeight (extend_coordinates_1 ξ) ^ G.totalDegree := by
  set d := Module.finrank ℚ K with hd
  set D := G.totalDegree with hD
  have hN := one_le_coeff_norm_of_ne_zero G hG
  rw [NumberField.mulHeight_eq (extend_coordinates_ne_zero ξ), NumberField.mulHeight₁_eq]
  have hA : ∏ v : InfinitePlace K, max (v (MvPolynomial.aeval ξ G)) 1 ^ v.mult ≤
      (coefficient_complexity G : ℝ) ^ d * (∏ v : InfinitePlace K, (⨆ o, v (extend_coordinates_1 ξ o)) ^ v.mult) ^ D := by
    calc ∏ v : InfinitePlace K, max (v (MvPolynomial.aeval ξ G)) 1 ^ v.mult
        ≤ ∏ v : InfinitePlace K, ((coefficient_complexity G : ℝ) * (⨆ o, v (extend_coordinates_1 ξ o)) ^ D) ^ v.mult := by
          apply Finset.prod_le_prod₀
          · intro v _
            exact pow_nonneg ((zero_le_one).trans (le_max_right _ _)) _
          · intro v _
            have hM := one_le_extended_coordinate_sup (fun z => v z) (map_one v) ξ
            apply pow_le_pow_left₀ ((zero_le_one).trans (le_max_right _ _))
            refine max_le ?_ (one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hM))
            exact infinite_place_aeval_le v.val (fun z => (infinite_place_int_cast v z).le) ξ _ hM
              (fun i => coordinate_le_extended_sup (fun z => v z) ξ i) G
      _ = (coefficient_complexity G : ℝ) ^ d * (∏ v : InfinitePlace K, (⨆ o, v (extend_coordinates_1 ξ o)) ^ v.mult) ^ D := by
          rw [← Finset.prod_pow]
          simp_rw [mul_pow, ← pow_mul]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          apply Finset.prod_congr rfl
          intro v _
          rw [mul_comm]
  have hB : ∏ᶠ v : FinitePlace K, max (v (MvPolynomial.aeval ξ G)) 1 ≤
      (∏ᶠ v : FinitePlace K, (⨆ o, v (extend_coordinates_1 ξ o))) ^ D := by
    calc ∏ᶠ v : FinitePlace K, max (v (MvPolynomial.aeval ξ G)) 1
        ≤ ∏ᶠ v : FinitePlace K, (⨆ o, v (extend_coordinates_1 ξ o)) ^ D := by
          apply finprod_le_finprod_of_finite_support (fun v => le_max_right _ _)
          · intro v
            have hM := one_le_extended_coordinate_sup (fun z => v z) (map_one v) ξ
            refine max_le ?_ (one_le_pow₀ hM)
            exact finite_place_aeval_le v.val (finite_place_nonarchimedean_1 v) (fun z => finite_place_int_cast_le_one_1 v z) ξ _ hM
              (fun i => coordinate_le_extended_sup (fun z => v z) ξ i) G
          · exact (finite_support_extended_sup ξ).pow D
      _ = _ := (finprod_pow (finite_support_extended_sup ξ) D).symm
  have hF0 : 0 ≤ ∏ᶠ v : FinitePlace K, max (v (MvPolynomial.aeval ξ G)) 1 :=
    finprod_nonneg (fun v => (zero_le_one).trans (le_max_right _ _))
  have analytic_geometry : 0 ≤ (coefficient_complexity G : ℝ) ^ d * (∏ v : InfinitePlace K, (⨆ o, v (extend_coordinates_1 ξ o)) ^ v.mult) ^ D := by
    have : 0 ≤ ∏ v : InfinitePlace K, (⨆ o, v (extend_coordinates_1 ξ o)) ^ v.mult :=
      Finset.prod_nonneg (fun v _ =>
        pow_nonneg ((zero_le_one).trans (one_le_extended_coordinate_sup (fun z => v z) (map_one v) ξ)) _)
    positivity
  calc (∏ v : InfinitePlace K, max (v (MvPolynomial.aeval ξ G)) 1 ^ v.mult) *
        ∏ᶠ v : FinitePlace K, max (v (MvPolynomial.aeval ξ G)) 1
      ≤ ((coefficient_complexity G : ℝ) ^ d * (∏ v : InfinitePlace K, (⨆ o, v (extend_coordinates_1 ξ o)) ^ v.mult) ^ D) *
          (∏ᶠ v : FinitePlace K, (⨆ o, v (extend_coordinates_1 ξ o))) ^ D :=
        mul_le_mul hA hB hF0 analytic_geometry
    _ = _ := by ring

end

end residue_matrix_condition_6.G.NumberFieldHeights

namespace residue_matrix_condition_6.G

open NumberField Height

theorem modular_height_bound : residue_matrix_condition_6.G.polynomial_root_height_condition := by
  intro K _ _ ι _ G ξ
  by_cases hG : G = 0
  · subst hG
    simp [coefficient_complexity]
  have h := NumberFieldHeights.mul_height_eval_le_complexity_mul_height_pow K ι G ξ hG
  have hN := NumberFieldHeights.one_le_coeff_norm_of_ne_zero G hG
  rw [Height.logHeight_eq_log_mulHeight, Height.logHeight₁_eq_log_mulHeight₁]
  have h2 := Real.log_le_log (mulHeight₁_pos _) h
  rw [Real.log_mul (pow_pos (by linarith) _).ne' (pow_pos (mulHeight_pos _) _).ne',
    Real.log_pow, Real.log_pow] at h2
  linarith

end residue_matrix_condition_6.G

namespace residue_matrix_condition_6.G.NumberFieldHeights

open NumberField Polynomial Height Real

noncomputable section

variable {K : Type} [Field K]

lemma archimedean_root_bound (w : AbsoluteValue K ℝ) (hw : ∀ z : ℤ, w (z : K) = |(z : ℝ)|) (c : ℕ → ℤ) (m : ℕ)
    (α : K)
    (hrel : ((c (m + 1) : ℤ) : K) * α ^ (m + 1) = -∑ i ∈ Finset.range (m + 1), (c i : K) * α ^ i) :
    |((c (m + 1) : ℤ) : ℝ)| * max (w α) 1 ≤
      ∑ i ∈ Finset.range (m + 1), |((c i : ℤ) : ℝ)| + |((c (m + 1) : ℤ) : ℝ)| := by
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (m + 1), |((c i : ℤ) : ℝ)| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  rcases le_or_gt (w α) 1 with h | h
  · rw [max_eq_right h, mul_one]
    linarith
  · rw [max_eq_left h.le]
    have hpos : 0 < w α ^ m := pow_pos (by linarith) _
    have e1 : w (((c (m + 1) : ℤ) : K) * α ^ (m + 1)) = w α ^ m * (|((c (m + 1) : ℤ) : ℝ)| * w α) := by
      rw [map_mul, hw, map_pow, pow_succ]
      ring
    have e2 : w (((c (m + 1) : ℤ) : K) * α ^ (m + 1)) ≤
        w α ^ m * ∑ i ∈ Finset.range (m + 1), |((c i : ℤ) : ℝ)| := by
      rw [hrel, w.map_neg, Finset.mul_sum]
      refine (w.sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro i hi
      rw [map_mul, map_pow, hw, mul_comm]
      have hi' : i ≤ m := by
        simp only [Finset.mem_range] at hi
        omega
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.le hi') (abs_nonneg _)
    rw [e1] at e2
    have := le_of_mul_le_mul_left e2 hpos
    linarith [abs_nonneg ((c (m + 1) : ℤ) : ℝ)]

lemma nonarchimedean_root_bound_2 (w : AbsoluteValue K ℝ) (hna : IsNonarchimedean w) (hw : ∀ z : ℤ, w (z : K) ≤ 1)
    (c : ℕ → ℤ) (m : ℕ) (α : K) (ha : 0 < w ((c (m + 1) : ℤ) : K))
    (hrel : ((c (m + 1) : ℤ) : K) * α ^ (m + 1) = -∑ i ∈ Finset.range (m + 1), (c i : K) * α ^ i) :
    max (w α) 1 ≤ (w ((c (m + 1) : ℤ) : K))⁻¹ := by
  rcases le_or_gt (w α) 1 with h | h
  · rw [max_eq_right h]
    exact (one_le_inv₀ ha).mpr (hw _)
  · rw [max_eq_left h.le]
    have hpos : 0 < w α ^ m := pow_pos (by linarith) _
    have e1 : w (((c (m + 1) : ℤ) : K) * α ^ (m + 1)) =
        w α ^ m * (w ((c (m + 1) : ℤ) : K) * w α) := by
      rw [map_mul, map_pow, pow_succ]
      ring
    have e2 : w (((c (m + 1) : ℤ) : K) * α ^ (m + 1)) ≤ w α ^ m * 1 := by
      rw [hrel, w.map_neg, mul_one]
      refine (hna.apply_sum_le).trans ?_
      refine Real.iSup_le (fun i => ?_) hpos.le
      have hi' : (i : ℕ) ≤ m := by
        have := i.2
        simp only [Finset.mem_range] at this
        omega
      rw [map_mul, map_pow]
      calc w ((c i : ℤ) : K) * w α ^ (i : ℕ) ≤ 1 * w α ^ m :=
            mul_le_mul (hw _) (pow_le_pow_right₀ h.le hi') (pow_nonneg (w.nonneg _) _) zero_le_one
        _ = w α ^ m := one_mul _
    rw [e1] at e2
    have h3 := le_of_mul_le_mul_left e2 hpos
    calc w α = (w ((c (m + 1) : ℤ) : K))⁻¹ * (w ((c (m + 1) : ℤ) : K) * w α) := by
          field_simp
      _ ≤ (w ((c (m + 1) : ℤ) : K))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr ha.le)
      _ = _ := mul_one _

lemma nat_degree_pos_of_root_2 {R : Type} [Field R] [CharZero R] (G : ℤ[X]) (x : R) (hG : G ≠ 0)
    (hx : aeval x G = 0) : 1 ≤ G.natDegree := by
  by_contra h
  have h0 : G.natDegree = 0 := by omega
  have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
  rw [hC, aeval_C, eq_intCast] at hx
  have h1 : G.coeff 0 = 0 := by exact_mod_cast hx
  apply hG
  rw [hC, h1, map_zero]

lemma one_le_place_polynomial_value (G : ℤ[X]) (hG : G ≠ 0) : (1 : ℝ) ≤ place_polynomial_value G := by
  have hs : G.natDegree ∈ G.support := Polynomial.natDegree_mem_support_of_nonzero hG
  have hc : G.coeff G.natDegree ≠ 0 := Polynomial.mem_support_iff.mp hs
  have h : 1 ≤ place_polynomial_value G := by
    unfold place_polynomial_value
    exact le_trans (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hc))
      (Finset.single_le_sum (f := fun i => (G.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hs)
  exact_mod_cast h

theorem mul_height_root_le_polynomial_size_pow (K : Type) [Field K] [NumberField K] (G : ℤ[X]) (α : K) (hG : G ≠ 0)
    (hα : aeval α G = 0) : mulHeight₁ α ≤ (place_polynomial_value G : ℝ) ^ Module.finrank ℚ K := by
  set d := Module.finrank ℚ K with hd
  obtain ⟨m, hm⟩ : ∃ m, G.natDegree = m + 1 := ⟨G.natDegree - 1, by
    have := nat_degree_pos_of_root_2 G α hG hα
    omega⟩
  have ha : G.coeff (m + 1) ≠ 0 := by
    rw [← hm]
    exact Polynomial.leadingCoeff_ne_zero.mpr hG
  have hsum := Polynomial.aeval_eq_sum_range (p := G) α
  rw [hα, hm, Finset.sum_range_succ] at hsum
  simp only [zsmul_eq_mul] at hsum
  have hrel : ((G.coeff (m + 1) : ℤ) : K) * α ^ (m + 1) =
      -∑ i ∈ Finset.range (m + 1), (G.coeff i : K) * α ^ i := by
    linear_combination -hsum
  have hnorm : (place_polynomial_value G : ℝ) = ∑ i ∈ Finset.range (m + 1), |((G.coeff i : ℤ) : ℝ)| +
      |((G.coeff (m + 1) : ℤ) : ℝ)| := by
    have h1 : place_polynomial_value G = ∑ i ∈ Finset.range (G.natDegree + 1), (G.coeff i).natAbs := by
      unfold place_polynomial_value
      apply Finset.sum_subset (Polynomial.supp_subset_range_natDegree_succ)
      intro i _ hi
      rw [Polynomial.notMem_support_iff.mp hi, Int.natAbs_zero]
    rw [h1, hm, Finset.sum_range_succ, Nat.cast_add, Nat.cast_sum]
    simp only [Nat.cast_natAbs, Int.cast_abs]
  have h_mem_925 : 0 < |((G.coeff (m + 1) : ℤ) : ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
  have haK : ((G.coeff (m + 1) : ℤ) : K) ≠ 0 := by exact_mod_cast ha
  rw [NumberField.mulHeight₁_eq]
  have hA : ∏ v : InfinitePlace K, max (v α) 1 ^ v.mult ≤
      ((place_polynomial_value G : ℝ) / |((G.coeff (m + 1) : ℤ) : ℝ)|) ^ d := by
    calc ∏ v : InfinitePlace K, max (v α) 1 ^ v.mult
        ≤ ∏ v : InfinitePlace K, ((place_polynomial_value G : ℝ) / |((G.coeff (m + 1) : ℤ) : ℝ)|) ^ v.mult := by
          apply Finset.prod_le_prod₀
          · intro v _
            exact pow_nonneg ((zero_le_one).trans (le_max_right _ _)) _
          · intro v _
            apply pow_le_pow_left₀ ((zero_le_one).trans (le_max_right _ _))
            rw [le_div_iff₀ h_mem_925, mul_comm, hnorm]
            exact archimedean_root_bound v.val (fun z => infinite_place_int_cast v z) G.coeff m α hrel
      _ = _ := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hg : Function.HasFiniteMulSupport
      (fun v : FinitePlace K => (v ((G.coeff (m + 1) : ℤ) : K))⁻¹) :=
    (FinitePlace.hasFiniteMulSupport haK).inv
  have hB : ∏ᶠ v : FinitePlace K, max (v α) 1 ≤ |((G.coeff (m + 1) : ℤ) : ℝ)| ^ d := by
    calc ∏ᶠ v : FinitePlace K, max (v α) 1
        ≤ ∏ᶠ v : FinitePlace K, (v ((G.coeff (m + 1) : ℤ) : K))⁻¹ := by
          apply finprod_le_finprod_of_finite_support (fun v => le_max_right _ _) _ hg
          intro v
          exact nonarchimedean_root_bound_2 v.val (finite_place_nonarchimedean_1 v) (fun z => finite_place_int_cast_le_one_1 v z) G.coeff m α
            (FinitePlace.pos_iff.mpr haK) hrel
      _ = _ := by
          rw [finprod_inv_distrib, finprod_finite_places_eq_inv_pow (K := K) _ ha, inv_inv]
  have hF0 : 0 ≤ ∏ᶠ v : FinitePlace K, max (v α) 1 :=
    finprod_nonneg (fun v => (zero_le_one).trans (le_max_right _ _))
  have lie_103 : 0 ≤ ((place_polynomial_value G : ℝ) / |((G.coeff (m + 1) : ℤ) : ℝ)|) ^ d := by positivity
  calc (∏ v : InfinitePlace K, max (v α) 1 ^ v.mult) * ∏ᶠ v : FinitePlace K, max (v α) 1
      ≤ ((place_polynomial_value G : ℝ) / |((G.coeff (m + 1) : ℤ) : ℝ)|) ^ d *
          |((G.coeff (m + 1) : ℤ) : ℝ)| ^ d := mul_le_mul hA hB hF0 lie_103
    _ = (place_polynomial_value G : ℝ) ^ d := by
        rw [← mul_pow, div_mul_cancel₀ _ h_mem_925.ne']

end

end residue_matrix_condition_6.G.NumberFieldHeights

namespace residue_matrix_condition_6.G

open NumberField Height Polynomial IntermediateField

theorem modular_logarithmic_bound : residue_matrix_condition_6.G.local_height_bound_condition := by
  intro F _ _ G l hG hl
  have halg : IsAlgebraic ℚ l := by
    refine ⟨G.map (algebraMap ℤ ℚ), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).mpr hG
    · rw [Polynomial.aeval_map_algebraMap]
      exact hl
  have hint : IsIntegral ℚ l := halg.isIntegral
  have exists_weighted_homogeneous_monic_relation := NumberFieldHeights.nat_degree_pos_of_root_2 G l hG hl
  have h_le_2006 : 0 ≤ Real.log (G.natDegree : ℝ) :=
    Real.log_nonneg (by exact_mod_cast exists_weighted_homogeneous_monic_relation)
  have : FiniteDimensional ℚ ℚ⟮l⟯ := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField ℚ⟮l⟯ := {}
  have hα : aeval (AdjoinSimple.gen ℚ l) G = 0 := by
    apply (algebraMap ℚ⟮l⟯ F).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    exact hl
  have hb := NumberFieldHeights.mul_height_root_le_polynomial_size_pow ℚ⟮l⟯ G _ hG hα
  have hD : 0 < Module.finrank ℚ ℚ⟮l⟯ := Module.finrank_pos
  have hN1 := NumberFieldHeights.one_le_place_polynomial_value G hG
  have key : absMulHeight₁ l ≤ place_polynomial_value G := by
    unfold absMulHeight₁
    rw [dif_pos hint]
    have h1 := Real.rpow_le_rpow (mulHeight₁_nonneg _) hb
      (inv_nonneg.mpr (Nat.cast_nonneg (Module.finrank ℚ ℚ⟮l⟯)))
    rw [Real.pow_rpow_inv_natCast (by linarith) hD.ne'] at h1
    exact h1
  have hpos : 0 < absMulHeight₁ l := by
    unfold absMulHeight₁
    rw [dif_pos hint]
    exact Real.rpow_pos_of_pos (mulHeight₁_pos _) _
  show Real.log (absMulHeight₁ l) ≤ _
  have := Real.log_le_log hpos key
  linarith

end residue_matrix_condition_6.G
