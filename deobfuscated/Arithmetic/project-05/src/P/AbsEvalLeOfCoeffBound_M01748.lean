module
public import P.IdealHeightCondition_M76318

@[expose] public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open Polynomial Finset Real

private lemma card_box_filter_le_sum {n : ℕ} (a b : Fin (n + 1) → ℤ)
    (Q : ℤ → (Fin n → ℤ) → Prop) [∀ t y, Decidable (Q t y)] :
    #{x ∈ Icc a b | Q (x 0) (Fin.tail x)} ≤
      ∑ y ∈ Icc (Fin.tail a) (Fin.tail b), #{t ∈ Icc (a 0) (b 0) | Q t y} := by
  classical
  calc #{x ∈ Icc a b | Q (x 0) (Fin.tail x)}
      = ∑ y ∈ Icc (Fin.tail a) (Fin.tail b),
          #{x ∈ {x ∈ Icc a b | Q (x 0) (Fin.tail x)} | Fin.tail x = y} := by
        apply card_eq_sum_card_fiberwise
        intro x hx
        simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hx
        simp only [coe_Icc, Set.mem_Icc]
        exact ⟨fun i => hx.1.1 i.succ, fun i => hx.1.2 i.succ⟩
    _ ≤ _ := by
        refine sum_le_sum fun y _ => card_le_card_of_injOn (fun x => x 0) ?_ ?_
        · intro x hx
          simp only [coe_filter, mem_filter, mem_Icc, Set.mem_ofPred_eq] at hx ⊢
          obtain ⟨⟨⟨h1, h2⟩, hQ⟩, rfl⟩ := hx
          exact ⟨⟨h1 0, h2 0⟩, hQ⟩
        · intro x hx x' hx' h
          simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
          funext i
          cases i using Fin.cases with
          | zero => exact h
          | succ i => exact congrFun (hx.2.trans hx'.2.symm) i

private lemma card_box_head_tail {n : ℕ} (a b : Fin (n + 1) → ℤ) :
    (#(Icc a b) : ℝ) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
  rw [Pi.card_Icc, Pi.card_Icc, Fin.prod_univ_succ]
  push_cast
  rfl

private lemma card_residue_interval_le {p : ℕ} (hp : 0 < p) {a₀ b₀ : ℤ} (hab : a₀ ≤ b₀)
    (r : ZMod p) :
    (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℝ) ≤
      ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have key : #{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} ≤
      #(Icc (0 : ℤ) ((b₀ - a₀) / p)) := by
    apply card_le_card_of_injOn (fun t => (t - a₀) / p)
    · intro t ht
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ht
      simp only [coe_Icc, Set.mem_Icc]
      exact ⟨Int.ediv_nonneg (by omega) hp'.le, Int.ediv_le_ediv hp' (by omega)⟩
    · intro t ht t' ht' h
      simp only [coe_filter, Set.mem_ofPred_eq] at ht ht'
      have hm : (t - a₀) % p = (t' - a₀) % p :=
        Int.ModEq.sub_right a₀ ((ZMod.intCast_eq_intCast_iff _ _ _).1 (ht.2.trans ht'.2.symm))
      have e1 := Int.mul_ediv_add_emod (t - a₀) p
      have e2 := Int.mul_ediv_add_emod (t' - a₀) p
      simp only at h
      rw [h, hm] at e1
      linarith
  have hq : 0 ≤ (b₀ - a₀) / p := Int.ediv_nonneg (by omega) hp'.le
  have hmul : (b₀ - a₀) / p * p ≤ b₀ - a₀ := Int.ediv_mul_le _ hp'.ne'
  rw [Int.card_Icc, sub_zero] at key
  have grading_compatibility_of_conjugation : (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℤ) ≤
      (b₀ - a₀) / p + 1 := by
    rw [← Int.toNat_of_nonneg (show 0 ≤ (b₀ - a₀) / p + 1 by omega)]
    exact_mod_cast key
  have commutator_of_weight_vector : (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℝ) ≤
      (((b₀ - a₀) / p : ℤ) : ℝ) + 1 := by
    exact_mod_cast grading_compatibility_of_conjugation
  have hmul' : (((b₀ - a₀) / p : ℤ) : ℝ) * p ≤ ((b₀ - a₀ : ℤ) : ℝ) := by
    exact_mod_cast hmul
  have h_loc_18163 : (0 : ℝ) < p := by exact_mod_cast hp
  have : (((b₀ - a₀) / p : ℤ) : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p := by
    rw [le_div_iff₀ h_loc_18163]; exact hmul'
  linarith

private lemma card_polynomial_roots_interval_le {p : ℕ} (hp : p.Prime) {g : ℤ[X]}
    (hg : g.map (Int.castRingHom (ZMod p)) ≠ 0) {a₀ b₀ : ℤ} (hab : a₀ ≤ b₀) :
    (#{t ∈ Icc a₀ b₀ | (p : ℤ) ∣ g.eval t} : ℝ) ≤
      g.natDegree * (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := by
  classical
  have := Fact.mk hp
  set s := {t ∈ Icc a₀ b₀ | (p : ℤ) ∣ g.eval t}
  set f : ℤ → ZMod p := fun t => (t : ZMod p)
  have hroots : s.image f ⊆ (g.map (Int.castRingHom (ZMod p))).roots.toFinset := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hr
    rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
    simp only [f, eval_intCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (mem_filter.1 ht).2
  have himage : (#(s.image f) : ℝ) ≤ g.natDegree := by
    have h1 := card_le_card hroots
    have h2 := Multiset.toFinset_card_le (g.map (Int.castRingHom (ZMod p))).roots
    have h3 := card_roots' (g.map (Int.castRingHom (ZMod p)))
    have h4 := natDegree_map_le (f := Int.castRingHom (ZMod p)) (p := g)
    exact_mod_cast h1.trans (h2.trans (h3.trans h4))
  have hlo_133 : ∀ r ∈ s.image f,
      (#{t ∈ s | f t = r} : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
    intro r _
    refine le_trans ?_ (card_residue_interval_le hp.pos hab r)
    exact_mod_cast card_le_card fun t ht => by
      simp only [s, f, mem_filter] at ht ⊢
      exact ⟨ht.1.1, ht.2⟩
  have hB : (0 : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
    have : (0 : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ b₀ - a₀)
    positivity
  calc (#s : ℝ) = ∑ r ∈ s.image f, (#{t ∈ s | f t = r} : ℝ) := by
        exact_mod_cast card_eq_sum_card_image f s
    _ ≤ ∑ r ∈ s.image f, (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := sum_le_sum hlo_133
    _ = #(s.image f) * (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right himage hB

private lemma map_ne_zero_of_not_dvd_coeff {p : ℕ} {g : ℤ[X]} {j : ℕ} (hj : ¬ (p : ℤ) ∣ g.coeff j) :
    g.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  apply hj
  have := congrArg (fun q => q.coeff j) h
  simp only [coeff_map, coeff_zero, eq_intCast] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this

private lemma abs_eval_le_of_coeff_bound_1 {n : ℕ} (R : MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) {X : ℝ}
    (hX : 1 ≤ X) (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |((MvPolynomial.eval y R : ℤ) : ℝ)| ≤
      (∑ m ∈ R.support, |(R.coeff m : ℝ)|) * X ^ R.totalDegree := by
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ i, |(y i : ℝ) ^ m i| ≤ ∏ i, X ^ m i :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hy i) _
    _ = X ^ (∑ i, m i) := prod_pow_eq_pow_sum _ _ _
    _ ≤ X ^ R.totalDegree := by
        apply pow_le_pow_right₀ hX
        have := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma pow_card_large_primes_le {N : ℤ} (hN : N ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    T ^ #(N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ)) ≤ |(N : ℝ)| := by
  set S := N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ)
  calc T ^ #S = ∏ _p ∈ S, T := (prod_const _).symm
    _ ≤ ∏ p ∈ S, (p : ℝ) :=
        prod_le_prod₀ (fun _ _ => hT) fun p hp => (mem_filter.1 hp).2.le
    _ = ((∏ p ∈ S, p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (N.natAbs : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hN)
          ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
            (Nat.prod_primeFactors_dvd _))
    _ = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

private lemma card_large_prime_factors_le {N : ℤ} (hN : N ≠ 0) {X η M : ℝ} {D : ℕ}
    (hη : 0 < η) (hX : 1 ≤ X) (hM : M < X) (hNX : |(N : ℝ)| ≤ M * X ^ D) :
    #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) ≤
      ⌈(D + 1 : ℝ) / η⌉₊ := by
  classical
  by_contra hk
  push Not at hk
  have h1 := pow_card_large_primes_le hN (T := X ^ η) (by positivity)
  have h2 : X ^ ((D + 1 : ℕ) : ℝ) ≤
      (X ^ η) ^ #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) := by
    rw [← Real.rpow_natCast (X ^ η), ← Real.rpow_mul (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hX
    have := Nat.lt_of_ceil_lt hk
    rw [div_lt_iff₀ hη] at this
    push_cast
    linarith
  have h3 : M * X ^ D < X ^ ((D + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_succ]
    have : 0 < X ^ D := by positivity
    nlinarith
  linarith

private lemma card_support_le_of_homogeneous {n E : ℕ} (R : MvPolynomial (Fin n) ℤ) (hR : R.totalDegree ≤ E) :
    #R.support ≤ (E + 1) ^ n := by
  calc #R.support ≤ #(Fintype.piFinset fun _ : Fin n => range (E + 1)) := by
        refine card_le_card_of_injOn (fun m => ⇑m) (fun m hm => ?_)
          (fun m _ m' _ h => DFunLike.coe_injective h)
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
        intro i
        exact Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf i (Finset.mem_coe.1 hm)).trans
          ((MvPolynomial.degreeOf_le_totalDegree R i).trans hR))
    _ = (E + 1) ^ n := by simp

private lemma abs_eval_mv_polynomial_le {n E finite_permutation_bound : ℕ} {R : MvPolynomial (Fin n) ℤ}
    (hR : UniformBasisBound E finite_permutation_bound R) (y : Fin n → ℤ) {X : ℝ} (hX : 1 ≤ X) (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |((MvPolynomial.eval y R : ℤ) : ℝ)| ≤ ((E : ℝ) + 1) ^ n * finite_permutation_bound * X ^ E := by
  refine (abs_eval_le_of_coeff_bound_1 R y hX hy).trans ?_
  have hsum : ∑ m ∈ R.support, |(R.coeff m : ℝ)| ≤ ((E : ℝ) + 1) ^ n * finite_permutation_bound := by
    calc ∑ m ∈ R.support, |(R.coeff m : ℝ)| ≤ ∑ _m ∈ R.support, (finite_permutation_bound : ℝ) :=
          sum_le_sum fun m _ => by exact_mod_cast hR.2 m
      _ = #R.support * (finite_permutation_bound : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((E : ℝ) + 1) ^ n * finite_permutation_bound := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast card_support_le_of_homogeneous R hR.1
  have ten_101 : X ^ R.totalDegree ≤ X ^ E := pow_le_pow_right₀ hX hR.1
  exact mul_le_mul hsum ten_101 (by positivity) (by positivity)

private lemma sum_inv_sq_le_inv {z : ℕ} (hz : 1 ≤ z) (N : ℕ) :
    ∑ i ∈ Ioo z N, ((i : ℝ) ^ 2)⁻¹ ≤ 1 / z := by
  have coordinate_height_bound_one : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have key : ∀ k : ℕ, ∑ i ∈ range k, (((z + 1 + i : ℕ) : ℝ) ^ 2)⁻¹ ≤
      1 / z - 1 / ((z : ℝ) + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hu : (0 : ℝ) < z + k := by linarith
      have hu1 : (0 : ℝ) < z + (k + 1) := by linarith
      have exists_square_parameter_configuration : (((z : ℝ) + 1 + k) ^ 2)⁻¹ ≤ 1 / ((z : ℝ) + k) - 1 / ((z : ℝ) + (k + 1)) := by
        rw [div_sub_div _ _ hu.ne' hu1.ne', inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (mul_pos hu hu1)]
        nlinarith
      push_cast at ih ⊢
      linarith
  have hsub : Ioo z N ⊆ (range N).image fun i => z + 1 + i := by
    intro i hi
    rw [mem_Ioo] at hi
    rw [mem_image]
    exact ⟨i - (z + 1), mem_range.2 (by omega), by omega⟩
  calc ∑ i ∈ Ioo z N, ((i : ℝ) ^ 2)⁻¹
      ≤ ∑ i ∈ (range N).image (fun i => z + 1 + i), ((i : ℝ) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ i ∈ range N, (((z + 1 + i : ℕ) : ℝ) ^ 2)⁻¹ :=
        sum_image fun x _ y _ h => by simpa using h
    _ ≤ 1 / z - 1 / ((z : ℝ) + N) := key N
    _ ≤ 1 / z := by
        have : (0 : ℝ) ≤ 1 / ((z : ℝ) + N) := by positivity
        linarith

theorem dedekind_polynomial_condition_1 : number_field_sieve_condition_1 := by
  classical
  intro int_109 n R G E finite_permutation_bound e hR hsize hG a z hz X hX lo hi hB
  obtain ⟨η, h_arg_14563⟩ : ∃ η : ℝ, 1 / ((a : ℝ) + 1) = η := ⟨_, rfl⟩
  rw [h_arg_14563] at hB
  have hη : 0 < η := by rw [← h_arg_14563]; positivity
  obtain ⟨h_mem_666, h_diff⟩ := int_109 n R E hR hsize.1
  obtain ⟨zc, h_arg_11066⟩ : ∃ zc : ℝ, (multidegree_bound n E : ℝ) = zc := ⟨_, rfl⟩
  simp only [h_arg_11066] at h_mem_666 h_diff
  have bounded_integral_weighted_coeff : 0 ≤ zc := h_arg_11066 ▸ Nat.cast_nonneg _
  obtain ⟨K, h_loc_10744⟩ : ∃ K : ℕ, (a + 1) * (E + 1) = K := ⟨_, rfl⟩
  have hconst : (elimination_bound_1 n E finite_permutation_bound e a : ℝ) =
      finite_permutation_bound + 2 * e * zc + zc + 2 * e * ((K : ℝ) + 1) := by
    rw [← h_arg_11066, ← h_loc_10744]; simp only [elimination_bound_1]; push_cast; ring
  have h_loc_8439 : (0 : ℝ) < z := by exact_mod_cast hz
  have h_le_2507 : (z : ℝ) ^ (a + 1) + ((E : ℝ) + 1) ^ n * finite_permutation_bound * 2 ^ E + 1 ≤ X := by
    have h := hX
    simp only [permutation_polynomial_bound] at h
    push_cast at h
    exact h
  have ten_101 : (0 : ℝ) ≤ (z : ℝ) ^ (a + 1) := by positivity
  have h_le_4150 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ (by norm_num)
  have h_loc_5016 : (0 : ℝ) ≤ ((E : ℝ) + 1) ^ n * finite_permutation_bound := by positivity
  have h_loc_13758 : ((E : ℝ) + 1) ^ n * finite_permutation_bound < X := by nlinarith
  have hX1 : 1 ≤ X := by nlinarith
  have h_loc_16777 : (z : ℝ) ≤ X ^ η := by
    have h1 : (z : ℝ) ^ (a + 1) ≤ X := by nlinarith
    calc (z : ℝ) = ((z : ℝ) ^ (a + 1)) ^ η := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_loc_8439.le, ← h_arg_14563]
          push_cast
          rw [mul_one_div_cancel (by positivity), Real.rpow_one]
      _ ≤ X ^ η := Real.rpow_le_rpow ten_101 h1 hη.le
  have hL : 0 < X ^ η := h_loc_8439.trans_le h_loc_16777
  by_cases h_mem_2001 : z < finite_permutation_bound
  · have h_loc_9833 : (1 : ℝ) ≤ finite_permutation_bound / z := by
      rw [one_le_div h_loc_8439]; exact_mod_cast h_mem_2001.le
    have h_loc_23420 : (finite_permutation_bound : ℝ) ≤ elimination_bound_1 n E finite_permutation_bound e a := by
      rw [hconst]
      have h1 : (0 : ℝ) ≤ 2 * e * zc := by positivity
      have h2 : (0 : ℝ) ≤ 2 * e * ((K : ℝ) + 1) := by positivity
      linarith
    refine le_trans (Nat.cast_le.2 (card_filter_le _ _)) ?_
    calc (#(Icc lo hi) : ℝ) ≤ finite_permutation_bound / z * #(Icc lo hi) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) h_loc_9833
      _ ≤ elimination_bound_1 n E finite_permutation_bound e a / z * #(Icc lo hi) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h_loc_23420 h_loc_8439.le) (Nat.cast_nonneg _)
  have h_le_1869 : finite_permutation_bound ≤ z := not_lt.1 h_mem_2001
  obtain ⟨m₁, hm₁⟩ : ∃ m, R.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hR (MvPolynomial.ext _ _ fun m => by simpa using h m)
  have h_le_4187 : ∀ p : ℕ, z < p → R.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro p h_lt_49 h_le_6326
    have hc : (p : ℤ) ∣ R.coeff m₁ := by
      have := congrArg (fun q => q.coeff m₁) h_le_6326
      simp only [MvPolynomial.coeff_map, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (this.trans (by simp))
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 hm₁) (Int.ofNat_dvd_left.1 hc)
    have h2 : ((R.coeff m₁).natAbs : ℤ) ≤ finite_permutation_bound := by
      rw [Int.natCast_natAbs]; exact hsize.2 m₁
    have h3 : (R.coeff m₁).natAbs ≤ finite_permutation_bound := by exact_mod_cast h2
    omega
  obtain ⟨g, hg⟩ : ∃ g : (Fin n → ℤ) → ℤ[X],
      ∀ y, g y = (MvPolynomial.finSuccEquiv ℤ n G).map (MvPolynomial.eval y) :=
    ⟨_, fun _ => rfl⟩
  have hd : ∀ y, (g y).natDegree ≤ e := fun y => by
    rw [hg]
    exact natDegree_map_le.trans ((MvPolynomial.natDegree_finSuccEquiv G).le.trans
      ((MvPolynomial.degreeOf_le_totalDegree G 0).trans hG))
  have hK : ∀ N : ℤ, N ≠ 0 → |(N : ℝ)| ≤ ((E : ℝ) + 1) ^ n * finite_permutation_bound * X ^ E →
      #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) ≤ K := by
    intro N hN hNX
    have h := card_large_prime_factors_le hN hη hX1 h_loc_13758 hNX
    have e1 : ((E : ℝ) + 1) / η = (K : ℝ) := by
      rw [← h_arg_14563, div_div_eq_mul_div, div_one, ← h_loc_10744]; push_cast; ring
    rwa [e1, Nat.ceil_natCast] at h
  have h_le_8100 : ∀ i, X ^ η ≤ ((hi i - lo i : ℤ) : ℝ) := fun i => (hB i).2.2
  have hab : lo 0 ≤ hi 0 := by
    have h0 : (0 : ℝ) < ((hi 0 - lo 0 : ℤ) : ℝ) := hL.trans_le (h_le_8100 0)
    have : (0 : ℤ) < hi 0 - lo 0 := by exact_mod_cast h0
    omega
  obtain ⟨L, h_loc_21268⟩ : ∃ L : ℝ, ((hi 0 - lo 0 : ℤ) : ℝ) = L := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, (#(Icc (lo 0) (hi 0)) : ℝ) = h := ⟨_, rfl⟩
  have h_loc_25219 : L + 1 = h := by
    have e : ((#(Icc (lo 0) (hi 0)) : ℕ) : ℤ) = hi 0 + 1 - lo 0 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    have e' : (#(Icc (lo 0) (hi 0)) : ℝ) = ((hi 0 + 1 - lo 0 : ℤ) : ℝ) := by exact_mod_cast e
    rw [← hh, e', ← h_loc_21268]; push_cast; ring
  have h_le_3843 : X ^ η ≤ L := h_loc_21268 ▸ h_le_8100 0
  have h_lt_325 : 0 ≤ L := hL.le.trans h_le_3843
  have log_height_linear_family : 0 ≤ h := by rw [← hh]; exact Nat.cast_nonneg _
  obtain ⟨B', hB'⟩ : ∃ s, Icc (Fin.tail lo) (Fin.tail hi) = s := ⟨_, rfl⟩
  have h_le_288 : (0 : ℝ) ≤ #B' := Nat.cast_nonneg _
  have height_bound_scaled_monomial : (#(Icc lo hi) : ℝ) = h * #B' := by rw [card_box_head_tail, hh, hB']
  have hlo_133 : ∀ (Q : ℤ → (Fin n → ℤ) → Prop) (f : (Fin n → ℤ) → ℝ),
      (∀ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | Q t y} : ℝ) ≤ f y) →
        (#{x ∈ Icc lo hi | Q (x 0) (Fin.tail x)} : ℝ) ≤ ∑ y ∈ B', f y := by
    intro Q f hf
    have h1 := card_box_filter_le_sum lo hi Q
    rw [hB'] at h1
    calc (#{x ∈ Icc lo hi | Q (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | Q t y} : ℝ) := by exact_mod_cast h1
      _ ≤ _ := sum_le_sum hf
  obtain ⟨QL, h_loc_23428⟩ : ∃ QL : ℕ → ℤ → (Fin n → ℤ) → Prop, ∀ p t y, QL p t y ↔
      (g y).map (Int.castRingHom (ZMod p)) ≠ 0 ∧ (p : ℤ) ∣ (g y).eval t :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have h_loc_17868 : ∀ p y, p.Prime →
      (#{t ∈ Icc (lo 0) (hi 0) | QL p t y} : ℝ) ≤ e * (L / p + 1) := by
    intro p y hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hB0 : 0 ≤ L / p + 1 := by have := div_nonneg h_lt_325 hp0.le; linarith
    by_cases hgm : (g y).map (Int.castRingHom (ZMod p)) ≠ 0
    · calc (#{t ∈ Icc (lo 0) (hi 0) | QL p t y} : ℝ)
          ≤ #{t ∈ Icc (lo 0) (hi 0) | (p : ℤ) ∣ (g y).eval t} := by
            exact_mod_cast card_le_card fun t ht => by
              simp only [mem_filter] at ht ⊢
              exact ⟨ht.1, ((h_loc_23428 _ _ _).1 ht.2).2⟩
        _ ≤ (g y).natDegree * (((hi 0 - lo 0 : ℤ) : ℝ) / p + 1) := card_polynomial_roots_interval_le hp hgm hab
        _ ≤ e * (L / p + 1) := by
            rw [h_loc_21268]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd y) hB0
    · rw [filter_false_of_mem fun t _ ht => hgm ((h_loc_23428 _ _ _).1 ht).1]
      simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB0
  obtain ⟨P, hP⟩ :
      ∃ P : Finset ℕ, ∀ p, p ∈ P ↔ p.Prime ∧ z < p ∧ p ≤ ⌊X ^ η⌋₊ :=
    ⟨(Ioc z ⌊X ^ η⌋₊).filter Nat.Prime, fun p => by
      simp only [mem_filter, mem_Ioc]; tauto⟩
  obtain ⟨complex_coordinate_families_condition, h_loc_15097⟩ : ∃ complex_coordinate_families_condition : (Fin n → ℤ) → Finset ℕ, ∀ y,
      complex_coordinate_families_condition y = (MvPolynomial.eval y R).natAbs.primeFactors.filter fun p : ℕ =>
        X ^ η < (p : ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨RationalGradedStabilizer, h_le_4957⟩ :
      ∃ RationalGradedStabilizer : (Fin n → ℤ) → Prop, ∀ y, RationalGradedStabilizer y ↔ MvPolynomial.eval y R = 0 :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨uniform_recursive_witness_bound, h_lt_508⟩ : ∃ uniform_recursive_witness_bound : ℕ → ℤ → (Fin n → ℤ) → Prop, ∀ p t y, uniform_recursive_witness_bound p t y ↔
      (p : ℤ) ∣ MvPolynomial.eval y R ∧ QL p t y := ⟨_, fun _ _ _ => Iff.rfl⟩
  obtain ⟨bounded_field_elements_2, h_loc_7348⟩ : ∃ bounded_field_elements_2 : ℤ → (Fin n → ℤ) → Prop, ∀ t y, bounded_field_elements_2 t y ↔
      MvPolynomial.eval y R ≠ 0 ∧ ∃ p ∈ complex_coordinate_families_condition y, QL p t y := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨h_loc_19311, h_le_1633⟩ :
      ∃ h_loc_19311 : ℤ → (Fin n → ℤ) → Prop, ∀ t y, h_loc_19311 t y ↔ ∃ p ∈ P, uniform_recursive_witness_bound p t y :=
    ⟨_, fun _ _ => Iff.rfl⟩
  refine le_trans (Nat.cast_le.2 (card_le_card (t := {x ∈ Icc lo hi | RationalGradedStabilizer (Fin.tail x)} ∪
    {x ∈ Icc lo hi | h_loc_19311 (x 0) (Fin.tail x)} ∪ {x ∈ Icc lo hi | bounded_field_elements_2 (x 0) (Fin.tail x)}) ?_)) ?_
  · intro x hx
    simp only [mem_filter, mem_union] at hx ⊢
    obtain ⟨hxB, p, hp, h_lt_49, h_loc_18163, ⟨j, hj⟩, h_loc_3522⟩ := hx
    have hG' : MvPolynomial.eval x G = (g (Fin.tail x)).eval (x 0) := by
      rw [hg, ← MvPolynomial.eval_eq_eval_mv_eval', Fin.cons_self_tail]
    have hgm : (g (Fin.tail x)).map (Int.castRingHom (ZMod p)) ≠ 0 :=
      map_ne_zero_of_not_dvd_coeff (j := j) (by rw [hg, coeff_map]; exact hj)
    rw [hG'] at h_loc_3522
    have h_loc_19685 := (h_loc_23428 p (x 0) (Fin.tail x)).2 ⟨hgm, h_loc_3522⟩
    by_cases hlo_118 : MvPolynomial.eval (Fin.tail x) R = 0
    · exact Or.inl (Or.inl ⟨hxB, (h_le_4957 _).2 hlo_118⟩)
    by_cases h_loc_6042 : p ≤ ⌊X ^ η⌋₊
    · exact Or.inl (Or.inr ⟨hxB, (h_le_1633 _ _).2 ⟨p, (hP p).2 ⟨hp, h_lt_49, h_loc_6042⟩,
        (h_lt_508 _ _ _).2 ⟨h_loc_18163, h_loc_19685⟩⟩⟩)
    · refine Or.inr ⟨hxB, (h_loc_7348 _ _).2 ⟨hlo_118, p, ?_, h_loc_19685⟩⟩
      rw [h_loc_15097, mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hp, Int.ofNat_dvd_left.1 h_loc_18163, Int.natAbs_ne_zero.2 hlo_118⟩,
        (Nat.floor_lt hL.le).1 (not_le.1 h_loc_6042)⟩
  have hA : (#{x ∈ Icc lo hi | RationalGradedStabilizer (Fin.tail x)} : ℝ) ≤ zc * #B' / X ^ η * h := by
    have h2 : ∀ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | RationalGradedStabilizer y} : ℝ) ≤ if RationalGradedStabilizer y then h else 0 := by
      intro y _
      split_ifs with hy
      · rw [filter_true_of_mem fun _ _ => hy, hh]
      · rw [filter_false_of_mem fun _ _ => hy]; simp
    have h3 : (#{y ∈ B' | RationalGradedStabilizer y} : ℝ) ≤ zc * #B' / X ^ η := by
      have h4 := h_diff (Fin.tail lo) (Fin.tail hi) (X ^ η) hL fun i => h_le_8100 i.succ
      rw [hB'] at h4
      rw [filter_congr fun y _ => h_le_4957 y]
      exact h4
    calc (#{x ∈ Icc lo hi | RationalGradedStabilizer (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', if RationalGradedStabilizer y then h else 0 := hlo_133 (fun _ y => RationalGradedStabilizer y) _ h2
      _ = #{y ∈ B' | RationalGradedStabilizer y} * h := by rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ zc * #B' / X ^ η * h := mul_le_mul_of_nonneg_right h3 log_height_linear_family
  have hSp : ∀ p ∈ P, (#{x ∈ Icc lo hi | uniform_recursive_witness_bound p (x 0) (Fin.tail x)} : ℝ) ≤
      2 * e * zc * #(Icc lo hi) * ((p : ℝ) ^ 2)⁻¹ := by
    intro p hpP
    obtain ⟨hp, h_lt_49, h_loc_6042⟩ := (hP p).1 hpP
    have hpX : (p : ℝ) ≤ X ^ η := (Nat.le_floor_iff hL.le).1 h_loc_6042
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have h_loc_18314 : (#{y ∈ B' | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤ zc * #B' / p := by
      have h4 := h_mem_666 p (Fin.tail lo) (Fin.tail hi) hp (h_le_4187 p h_lt_49)
        fun i => hpX.trans (h_le_8100 i.succ)
      rw [hB'] at h4
      exact h4
    have hy : ∀ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | uniform_recursive_witness_bound p t y} : ℝ) ≤
        if (p : ℤ) ∣ MvPolynomial.eval y R then e * (L / p + 1) else 0 := by
      intro y _
      split_ifs with hpy
      · refine le_trans ?_ (h_loc_17868 p y hp)
        exact_mod_cast card_le_card fun t ht => by
          simp only [mem_filter] at ht ⊢
          exact ⟨ht.1, ((h_lt_508 _ _ _).1 ht.2).2⟩
      · rw [filter_false_of_mem fun t _ ht => hpy ((h_lt_508 _ _ _).1 ht).1]; simp
    have hLp : L / p + 1 ≤ 2 * h / p := by
      have h1 : 1 ≤ L / p := (one_le_div hp0).2 (hpX.trans h_le_3843)
      have h2 : L / p ≤ h / p := div_le_div_of_nonneg_right (by linarith) hp0.le
      have h3 : 2 * h / p = h / p + h / p := by ring
      linarith
    calc (#{x ∈ Icc lo hi | uniform_recursive_witness_bound p (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', if (p : ℤ) ∣ MvPolynomial.eval y R then e * (L / p + 1) else 0 :=
          hlo_133 (uniform_recursive_witness_bound p) _ hy
      _ = #{y ∈ B' | (p : ℤ) ∣ MvPolynomial.eval y R} * (e * (L / p + 1)) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ zc * #B' / p * (e * (2 * h / p)) := by
          refine mul_le_mul h_loc_18314 (mul_le_mul_of_nonneg_left hLp (Nat.cast_nonneg _)) ?_ ?_
          · have := div_nonneg h_lt_325 hp0.le
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
          · exact div_nonneg (mul_nonneg bounded_integral_weighted_coeff h_le_288) hp0.le
      _ = 2 * e * zc * #(Icc lo hi) * ((p : ℝ) ^ 2)⁻¹ := by
          rw [height_bound_scaled_monomial]; field_simp
  have hM : (#{x ∈ Icc lo hi | h_loc_19311 (x 0) (Fin.tail x)} : ℝ) ≤
      2 * e * zc / z * #(Icc lo hi) := by
    have hsub : {x ∈ Icc lo hi | h_loc_19311 (x 0) (Fin.tail x)} ⊆
        P.biUnion fun p => {x ∈ Icc lo hi | uniform_recursive_witness_bound p (x 0) (Fin.tail x)} := by
      intro x hx
      simp only [mem_filter, mem_biUnion] at hx ⊢
      obtain ⟨p, hpP, hpx⟩ := (h_le_1633 _ _).1 hx.2
      exact ⟨p, hpP, hx.1, hpx⟩
    have hinv : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 1 / z := by
      calc ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹
          ≤ ∑ i ∈ Ioo z (⌊X ^ η⌋₊ + 1), ((i : ℝ) ^ 2)⁻¹ := by
            refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
            obtain ⟨_, h1, h2⟩ := (hP p).1 hp
            exact mem_Ioo.2 ⟨h1, by omega⟩
        _ ≤ 1 / z := sum_inv_sq_le_inv hz _
    have hB0 : 0 ≤ 2 * e * zc * #(Icc lo hi) :=
      mul_nonneg (mul_nonneg (by positivity) bounded_integral_weighted_coeff) (Nat.cast_nonneg _)
    calc (#{x ∈ Icc lo hi | h_loc_19311 (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ p ∈ P, (#{x ∈ Icc lo hi | uniform_recursive_witness_bound p (x 0) (Fin.tail x)} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ p ∈ P, 2 * e * zc * #(Icc lo hi) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum hSp
      _ = 2 * e * zc * #(Icc lo hi) * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ 2 * e * zc * #(Icc lo hi) * (1 / z) := mul_le_mul_of_nonneg_left hinv hB0
      _ = 2 * e * zc / z * #(Icc lo hi) := by ring
  have contains_special_linear_2 : (#{x ∈ Icc lo hi | bounded_field_elements_2 (x 0) (Fin.tail x)} : ℝ) ≤
      ∑ y ∈ B', (K : ℝ) * (e * (2 * h / X ^ η)) := by
    have hnn : (0 : ℝ) ≤ e * (2 * h / X ^ η) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) hL.le)
    refine hlo_133 bounded_field_elements_2 _ fun y hy => ?_
    by_cases hlo_118 : MvPolynomial.eval y R = 0
    · rw [filter_false_of_mem fun t _ ht => ((h_loc_7348 _ _).1 ht).1 hlo_118]
      simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hnn
    have h_loc_20036 : ∀ i, |(y i : ℝ)| ≤ X := by
      intro i
      rw [← hB', mem_Icc] at hy
      have h1 : ((lo i.succ : ℤ) : ℝ) ≤ y i := by exact_mod_cast hy.1 i
      have h2 : (y i : ℝ) ≤ hi i.succ := by exact_mod_cast hy.2 i
      have h3 := (hB i.succ).1
      have h4 := (hB i.succ).2.1
      rw [abs_le]
      constructor <;> linarith
    have hcard : #(complex_coordinate_families_condition y) ≤ K := by
      rw [h_loc_15097]; exact hK _ hlo_118 (abs_eval_mv_polynomial_le hsize y hX1 h_loc_20036)
    have hsub : {t ∈ Icc (lo 0) (hi 0) | bounded_field_elements_2 t y} ⊆
        (complex_coordinate_families_condition y).biUnion fun p => {t ∈ Icc (lo 0) (hi 0) | QL p t y} := by
      intro t ht
      simp only [mem_filter, mem_biUnion] at ht ⊢
      obtain ⟨_, p, hp, hq⟩ := (h_loc_7348 _ _).1 ht.2
      exact ⟨p, hp, ht.1, hq⟩
    calc (#{t ∈ Icc (lo 0) (hi 0) | bounded_field_elements_2 t y} : ℝ)
        ≤ ∑ p ∈ complex_coordinate_families_condition y, (#{t ∈ Icc (lo 0) (hi 0) | QL p t y} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ p ∈ complex_coordinate_families_condition y, (e : ℝ) * (2 * h / X ^ η) := by
          refine sum_le_sum fun p hp => ?_
          rw [h_loc_15097, mem_filter] at hp
          refine (h_loc_17868 p y (Nat.prime_of_mem_primeFactors hp.1)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have h1 : L / p ≤ L / X ^ η := div_le_div_of_nonneg_left h_lt_325 hL hp.2.le
          have h2 : L / X ^ η ≤ h / X ^ η := div_le_div_of_nonneg_right (by linarith) hL.le
          have h3 : 1 ≤ h / X ^ η := (one_le_div hL).2 (by linarith)
          have h4 : 2 * h / X ^ η = h / X ^ η + h / X ^ η := by ring
          linarith
      _ = #(complex_coordinate_families_condition y) * (e * (2 * h / X ^ η)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ K * (e * (2 * h / X ^ η)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnn
  calc (#({x ∈ Icc lo hi | RationalGradedStabilizer (Fin.tail x)} ∪ {x ∈ Icc lo hi | h_loc_19311 (x 0) (Fin.tail x)} ∪
        {x ∈ Icc lo hi | bounded_field_elements_2 (x 0) (Fin.tail x)}) : ℝ)
      ≤ #{x ∈ Icc lo hi | RationalGradedStabilizer (Fin.tail x)} + #{x ∈ Icc lo hi | h_loc_19311 (x 0) (Fin.tail x)} +
          #{x ∈ Icc lo hi | bounded_field_elements_2 (x 0) (Fin.tail x)} := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ zc * #B' / X ^ η * h + 2 * e * zc / z * #(Icc lo hi) +
          ∑ y ∈ B', (K : ℝ) * (e * (2 * h / X ^ η)) := add_le_add (add_le_add hA hM) contains_special_linear_2
    _ ≤ elimination_bound_1 n E finite_permutation_bound e a / z * #(Icc lo hi) := by
        rw [sum_const, nsmul_eq_mul, height_bound_scaled_monomial, hconst]
        have hnum : 0 ≤ zc + 2 * K * e := add_nonneg bounded_integral_weighted_coeff (by positivity)
        have key : (zc + 2 * K * e) / X ^ η ≤ (zc + 2 * K * e) / z :=
          div_le_div_of_nonneg_left hnum h_loc_8439 h_loc_16777
        have e1 : zc * #B' / X ^ η * h + #B' * (K * (e * (2 * h / X ^ η))) =
            (zc + 2 * K * e) / X ^ η * (h * #B') := by ring
        have height_bound_prod : (zc + 2 * K * e) / X ^ η * (h * #B') ≤
            (zc + 2 * K * e) / z * (h * #B') :=
          mul_le_mul_of_nonneg_right key (mul_nonneg log_height_linear_family h_le_288)
        have e2 : (finite_permutation_bound + 2 * e * zc + zc + 2 * e * ((K : ℝ) + 1)) / z * (h * #B') =
            (zc + 2 * K * e) / z * (h * #B') + 2 * e * zc / z * (h * #B') +
              (finite_permutation_bound + 2 * e) / z * (h * #B') := by ring
        have h_mem_588 : 0 ≤ (finite_permutation_bound + 2 * e) / z * (h * #B') :=
          mul_nonneg (div_nonneg (by positivity) h_loc_8439.le) (mul_nonneg log_height_linear_family h_le_288)
        linarith

end Corollaries_1.power_nonresonance
