import P.SmoothDiscriminantChart_M72512
import P.MatrixMeasureMulLe_M23272
import P.ExistsChartForParameterFiber_M12801
import P.WittEvaluationSubmoduleMono_M84673

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

section h_arg_8050
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private lemma teichmuller_add_verschiebung_shift (x : WittVector p R) :
    x = WittVector.teichmuller p (x.coeff 0) + WittVector.verschiebung (x.shift 1) := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · cases n with
    | zero => simp [WittVector.teichmuller_coeff_zero, WittVector.verschiebung_coeff_zero]
    | succ n =>
      rw [WittVector.teichmuller_coeff_pos p _ _ n.succ_pos, WittVector.verschiebung_coeff_succ,
        WittVector.shift_coeff, zero_add, Nat.add_comm]
  · intro k
    cases k with
    | zero => exact Or.inr (WittVector.verschiebung_coeff_zero _)
    | succ k => exact Or.inl (WittVector.teichmuller_coeff_pos p _ _ k.succ_pos)

private lemma mul_100 {x y : WittVector p R} {n : ℕ}
    (hy : ∀ i < n, y.coeff i = 0) : ∀ i < n, (x * y).coeff i = 0 := by
  intro i hi
  rw [WittVector.eq_iterate_verschiebung hy, mul_comm, WittVector.iterate_verschiebung_mul_left]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi

private lemma add_101 {x y : WittVector p R} {n : ℕ} (hy : ∀ i < n, y.coeff i = 0) :
    ∀ i < n, (x + y).coeff i = x.coeff i := by
  intro i hi
  have h0 : WittVector.truncate n y = 0 := by
    ext k
    rw [WittVector.coeff_truncate, hy k k.isLt, TruncatedWittVector.coeff_zero]
  have h : WittVector.truncate n (x + y) = WittVector.truncate n x := by
    rw [map_add, h0, add_zero]
  have := congrArg (fun z => TruncatedWittVector.coeff (⟨i, hi⟩ : Fin n) z) h
  simpa only [WittVector.coeff_truncate] using this

variable [CharP R p]

private lemma frobenius_teichmuller (r : R) :
    WittVector.frobenius (WittVector.teichmuller p r) = WittVector.teichmuller p (r ^ p) := by
  ext n
  rw [WittVector.coeff_frobenius_charP]
  cases n with
  | zero => simp only [WittVector.teichmuller_coeff_zero]
  | succ n =>
    rw [WittVector.teichmuller_coeff_pos p _ _ n.succ_pos,
      WittVector.teichmuller_coeff_pos p _ _ n.succ_pos, zero_pow (Fact.out : p.Prime).ne_zero]

private lemma teichmuller_mul_coeff_3 (n : ℕ) : ∀ (r : R) (x : WittVector p R),
    (WittVector.teichmuller p r * x).coeff n = r ^ p ^ n * x.coeff n := by
  induction n with
  | zero =>
    intro r x
    simp only [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, pow_zero, pow_one]
  | succ n ih =>
    intro r x
    have h1 : WittVector.teichmuller p r * WittVector.teichmuller p (x.coeff 0) =
        WittVector.teichmuller p (r * x.coeff 0) := (map_mul (WittVector.teichmuller p) _ _).symm
    have h2 : WittVector.teichmuller p r * WittVector.verschiebung (x.shift 1) =
        WittVector.verschiebung (WittVector.teichmuller p (r ^ p) * x.shift 1) := by
      rw [mul_comm, ← WittVector.verschiebung_mul_frobenius, frobenius_teichmuller, mul_comm]
    have h3 : WittVector.teichmuller p r * x = WittVector.teichmuller p (r * x.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (r ^ p) * x.shift 1) := by
      conv_lhs => rw [teichmuller_add_verschiebung_shift x]
      rw [mul_add, h1, h2]
    rw [h3, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ _ n.succ_pos,
      zero_add, WittVector.verschiebung_coeff_succ, ih, WittVector.shift_coeff, ← pow_mul,
      ← pow_succ', Nat.add_comm 1 n]
    intro k
    cases k with
    | zero => exact Or.inr (WittVector.verschiebung_coeff_zero _)
    | succ k => exact Or.inl (WittVector.teichmuller_coeff_pos p _ _ k.succ_pos)

private lemma pow_105 {c : WittVector p R} (hc : c.coeff 0 = 0) :
    ∀ k i, i < k → (c ^ k).coeff i = 0 := by
  have hV : c = WittVector.verschiebung^[1] (c.shift 1) :=
    WittVector.eq_iterate_verschiebung (fun i hi => by
      have : i = 0 := by omega
      subst this; exact hc)
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    have hk : c ^ k = WittVector.verschiebung^[k] ((c ^ k).shift k) :=
      WittVector.eq_iterate_verschiebung ih
    have h : c ^ (k + 1) = WittVector.verschiebung^[k] ((c ^ k).shift k) *
        WittVector.verschiebung^[1] (c.shift 1) := by
      rw [← hk, ← hV, pow_succ]
    rw [h, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi

end h_arg_8050

private lemma inv_106 {R : Type} [CommRing R] (u u₁ t : R) (h : u * u₁ = 1) (n : ℕ) :
    u₁ = t * ∑ i ∈ Finset.range n, (1 - u * t) ^ i + u₁ * (1 - u * t) ^ n := by
  have h1 := mul_neg_geom_sum (1 - u * t) n
  rw [sub_sub_cancel] at h1
  linear_combination (-u₁) * h1 + (t * ∑ i ∈ Finset.range n, (1 - u * t) ^ i) * h

theorem mul_114 : pol_107 := by
  intro special_linear hSub p _ m K S _ _ _ _ u u₁ h_ne_zero_489 j hj
  rcases subsingleton_or_nontrivial S with hS | hS
  · have h0 : u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j = 0 := Subsingleton.elim _ _
    rw [h0]
    exact zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨hmono, bounded_field_representation_one, hmul, hgen, -, -, -, -⟩ := special_linear p K (m + 1) Unit S (fun _ => u)
  set J := witt_evaluation_submodule p K (m + 1) (fun _ : Unit => u) with blo_104
  set ub := u.coeff 0 with valuation_polynomial_data
  set b := u₁.coeff 0 with h_arg_12842
  have h_loc_18163 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hb : ub * b = 1 := by
    have := congrArg (fun z => WittVector.coeff z 0) h_ne_zero_489
    simpa only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] using this
  have hcomp : ∀ i ≤ m, u.coeff i ∈ J (((p ^ i : ℕ) : ℝ) / (p : ℝ) ^ m) := by
    intro i hi
    have h := hgen () i (by omega)
    have e : (1 : ℝ) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ (m + 1) = ((p ^ i : ℕ) : ℝ) / (p : ℝ) ^ m := by
      rw [one_mul, pow_succ, pow_succ, mul_div_mul_right _ _ h_loc_18163.ne', Nat.cast_pow]
    rw [e] at h
    exact h
  have hu0 : ub ∈ J ((1 : ℕ) / (p : ℝ) ^ m) := by simpa using hcomp 0 (Nat.zero_le _)
  have ten_101 : ∀ k : ℕ, ub ^ k ∈ J ((k : ℝ) / (p : ℝ) ^ m) := by
    intro k
    induction k with
    | zero => simpa using bounded_field_representation_one
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) / (p : ℝ) ^ m = (k : ℝ) / (p : ℝ) ^ m + (1 : ℕ) / (p : ℝ) ^ m := by
        push_cast; ring
      rw [pow_succ, e]
      exact hmul _ _ _ _ ih hu0
  let Φ : ℤ → Submodule K S := fun a =>
    if a < 0 then ⊥ else (J ((a.toNat : ℝ) / (p : ℝ) ^ m)).comap
        (LinearMap.mulLeft K (ub ^ a.toNat))
  have h_loc_9189 : ∀ (a : ℕ) (s : S), s ∈ Φ (a : ℤ) ↔ ub ^ a * s ∈ J ((a : ℝ) / (p : ℝ) ^ m) := by
    intro a s
    simp only [Φ, if_neg (by omega : ¬ ((a : ℤ) < 0)), Int.toNat_natCast, Submodule.mem_comap,
      LinearMap.mulLeft_apply]
  have h_loc_2282 : ∀ a : ℤ, a < 0 → Φ a = ⊥ := by
    intro a ha
    simp only [Φ, if_pos ha]
  have h_mono_8 : Monotone Φ := by
    intro a c hac
    by_cases ha : a < 0
    · rw [h_loc_2282 a ha]; exact bot_le
    obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp ha)
    obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (not_lt.mp ha) hac)
    have h_le_8098 : a' ≤ c' := by exact_mod_cast hac
    intro s hs
    rw [h_loc_9189] at hs ⊢
    have e1 : ub ^ c' * s = ub ^ (c' - a') * (ub ^ a' * s) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h_le_8098]
    have e2 : (c' : ℝ) / (p : ℝ) ^ m = ((c' - a' : ℕ) : ℝ) / (p : ℝ) ^ m + (a' : ℝ) /
        (p : ℝ) ^ m := by
      rw [Nat.cast_sub h_le_8098]; ring
    rw [e1, e2]
    exact hmul _ _ _ _ (ten_101 _) hs
  have h_loc_18636 : (1 : S) ∈ Φ 0 := by
    have h := (h_loc_9189 0 1).2 (by simpa using bounded_field_representation_one)
    exact h
  have h_le_6372 : ∀ a c, Φ a * Φ c ≤ Φ (a + c) := by
    intro a c
    by_cases ha : a < 0
    · rw [h_loc_2282 a ha, Submodule.bot_mul]; exact bot_le
    by_cases hc : c < 0
    · rw [h_loc_2282 c hc, Submodule.mul_bot]; exact bot_le
    obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp ha)
    obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hc)
    rw [Submodule.mul_le]
    intro s hs t ht
    rw [h_loc_9189] at hs ht
    rw [← Nat.cast_add, h_loc_9189]
    have e1 : ub ^ (a' + c') * (s * t) = (ub ^ a' * s) * (ub ^ c' * t) := by ring
    have e2 : ((a' + c' : ℕ) : ℝ) / (p : ℝ) ^ m =
        (a' : ℝ) / (p : ℝ) ^ m + (c' : ℝ) / (p : ℝ) ^ m := by
      push_cast; ring
    rw [e1, e2]
    exact hmul _ _ _ _ hs ht
  have hlo_115 : ∀ (k : ℕ) (s : S), s ∈ J ((k : ℝ) / (p : ℝ) ^ m) → b ^ k * s ∈ Φ (k : ℤ) := by
    intro k s hs
    rw [h_loc_9189, ← mul_assoc, ← mul_pow, hb, one_pow, one_mul]
    exact hs
  obtain ⟨h_loc_25145, h_loc_23907, -⟩ := hSub p m K S Empty Φ (fun _ => 0) h_mono_8 h_loc_18636 h_le_6372
  let G : ℤ → WittVector p S → Prop := fun γ a =>
    ∀ j ≤ m, a.coeff j ∈ Φ (-((p : ℤ) ^ j * (γ - 2 * (j : ℤ))))
  have hw : ∀ I : Mat_100 (fun _ : Empty => m + 1), Finsupp.weight (fun _ => (0 : ℤ)) I = 0 := by
    intro I; simp [Finsupp.weight_apply]
  have hto : ∀ γ a, G γ a → ∀ j ≤ m, ∀ I : Mat_100 (fun _ : Empty => m + 1),
      ((WittVector.map (C : S →+* Pol_101 S fun _ : Empty => m + 1) a).coeff j).coeff I ∈
        Φ (Finsupp.weight (fun _ => (0 : ℤ)) I - (p : ℤ) ^ j * (γ - 2 * (j : ℤ))) := by
    intro γ a ha j hj I
    rw [hw, zero_sub, WittVector.map_coeff, MvPolynomial.coeff_C]
    split_ifs
    · exact ha j hj
    · exact zero_mem _
  have hlo_120 : ∀ γ (a : WittVector p S), (∀ j ≤ m, ∀ I : Mat_100 (fun _ : Empty => m + 1),
      ((WittVector.map (C : S →+* Pol_101 S fun _ : Empty => m + 1) a).coeff j).coeff I ∈
        Φ (Finsupp.weight (fun _ => (0 : ℤ)) I - (p : ℤ) ^ j * (γ - 2 * (j : ℤ)))) → G γ a := by
    intro γ a ha j hj
    have h := ha j hj 0
    rw [hw, zero_sub, WittVector.map_coeff, MvPolynomial.coeff_zero_C] at h
    exact h
  have h_loc_10188 : ∀ γ a c, G γ a → G γ c → G γ (a + c) := by
    intro γ a c ha hc
    have h := (h_loc_25145 γ _ _ (hto γ a ha) (hto γ c hc)).1
    rw [← map_add] at h
    exact hlo_120 γ _ h
  have h_loc_3085 : ∀ γ a, G γ a → G γ (-a) := by
    intro γ a ha
    have h := (h_loc_25145 γ _ _ (hto γ a ha) (hto γ a ha)).2
    rw [← map_neg] at h
    exact hlo_120 γ _ h
  have h_loc_9902 : ∀ γ γ' a c, G γ a → G γ' c → G (γ + γ') (a * c) := by
    intro γ γ' a c ha hc
    have h := h_loc_23907 γ γ' _ _ (hto γ a ha) (hto γ' c hc)
    rw [← map_mul] at h
    exact hlo_120 (γ + γ') _ h
  have h_loc_20601 : ∀ γ, G γ 0 := by
    intro γ j _
    rw [WittVector.zero_coeff]
    exact zero_mem _
  have h_loc_4701 : G 0 1 := by
    intro j _
    cases j with
    | zero =>
      rw [WittVector.one_coeff_zero]
      simpa using h_loc_18636
    | succ j =>
      rw [WittVector.one_coeff_eq_of_pos p S (j + 1) j.succ_pos]
      exact zero_mem _
  have hT : G (-1) (WittVector.teichmuller p b) := by
    intro j _
    cases j with
    | zero =>
      rw [WittVector.teichmuller_coeff_zero]
      have h := hlo_115 1 1 (by simpa using hmono
                                  (by positivity : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) / (p : ℝ) ^ m) bounded_field_representation_one)
      rw [pow_one, mul_one] at h
      have e : -((p : ℤ) ^ (0 : ℕ) * (-1 - 2 * ((0 : ℕ) : ℤ))) = ((1 : ℕ) : ℤ) := by simp
      rw [e]
      exact h
    | succ j =>
      rw [WittVector.teichmuller_coeff_pos p _ _ j.succ_pos]
      exact zero_mem _
  have hA : G 0 (WittVector.teichmuller p b * u) := by
    intro j hj
    rw [teichmuller_mul_coeff_3]
    have h := hlo_115 (p ^ j) (u.coeff j) (hcomp j hj)
    cases j with
    | zero =>
      have e : b ^ p ^ 0 * u.coeff 0 = 1 := by
        simp only [pow_zero, pow_one]
        rw [← valuation_polynomial_data, mul_comm, hb]
      rw [e]
      simpa using h_loc_18636
    | succ j =>
      refine h_mono_8 ?_ h
      have h1 : (0 : ℤ) < (p : ℤ) ^ (j + 1) :=
        pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
      push_cast
      nlinarith
  have hc0 : (1 - WittVector.teichmuller p b * u).coeff 0 = 0 := by
    have h := congrArg (fun z => WittVector.coeff z 0)
      (sub_add_cancel (1 : WittVector p S) (WittVector.teichmuller p b * u))
    simp only [WittVector.add_coeff_zero, WittVector.one_coeff_zero, WittVector.mul_coeff_zero,
      WittVector.teichmuller_coeff_zero] at h
    rw [← valuation_polynomial_data, mul_comm b ub, hb] at h
    linear_combination h
  set c := 1 - WittVector.teichmuller p b * u with h_arg_12545
  have hco_100 : G 0 c := by
    rw [h_arg_12545, sub_eq_add_neg]
    exact h_loc_10188 0 _ _ h_loc_4701 (h_loc_3085 0 _ hA)
  have h_loc_3331 : ∀ i : ℕ, G 0 (c ^ i) := by
    intro i
    induction i with
    | zero => rw [pow_zero]; exact h_loc_4701
    | succ i ih =>
      rw [pow_succ]
      have h := h_loc_9902 0 0 _ _ ih hco_100
      rw [add_zero] at h
      exact h
  have h_loc_11854 : ∀ n : ℕ, G 0 (∑ i ∈ Finset.range n, c ^ i) := by
    intro n
    induction n with
    | zero => rw [Finset.sum_range_zero]; exact h_loc_20601 0
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact h_loc_10188 0 _ _ ih (h_loc_3331 n)
  have h_ne_zero_1114 : G (-1) (WittVector.teichmuller p b * ∑ i ∈ Finset.range (m + 1), c ^ i) := by
    have h := h_loc_9902 (-1) 0 _ _ hT (h_loc_11854 (m + 1))
    rw [add_zero] at h
    exact h
  have hsplit := inv_106 u u₁ (WittVector.teichmuller p b) h_ne_zero_489 (m + 1)
  rw [mul_comm u (WittVector.teichmuller p b), ← h_arg_12545] at hsplit
  have hei_109 : ∀ i < m + 1, (u₁ * c ^ (m + 1)).coeff i = 0 :=
    mul_100 (pow_105 hc0 (m + 1))
  have hj' : u₁.coeff j = (WittVector.teichmuller p b * ∑ i ∈ Finset.range (m + 1),
      c ^ i).coeff j := by
    conv_lhs => rw [hsplit]
    exact add_101 hei_109 j (by omega)
  have hfin := h_ne_zero_1114 j hj
  rw [← hj'] at hfin
  have e : -((p : ℤ) ^ j * (-1 - 2 * (j : ℤ))) = (((2 * j + 1) * p ^ j : ℕ) : ℤ) := by
    push_cast; ring
  rw [e, h_loc_9189] at hfin
  exact hfin

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102.Pri_101.PolynomialElimination_2
open Finset

private lemma wei_101 {α : Type} [Fintype α] (w : α → ℕ) (f : α →₀ ℕ) :
    Finsupp.weight w f = ∑ a, f a * w a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [smul_eq_mul]

private lemma ref_100 {p m N : ℕ} (I : Mat_100 fun _ : Fin N × Fin N => m + 1)
    (hsupp : ∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) {i k : Fin N} (hki : k < i) :
    exists_ring_maps_with_nilpotent_images p I (i, k) = 0 := by
  unfold exists_ring_maps_with_nilpotent_images
  rw [wei_101]
  refine Finset.sum_eq_zero fun v _ => ?_
  split_ifs with h
  · have wed_100 : I v = 0 := by
      by_contra eva_108
      have := hsupp v (Finsupp.mem_support_iff.2 eva_108)
      rw [h] at this
      exact absurd this (not_le.2 hki)
    simp [wed_100]
  · simp

private lemma dia_100 {p m N : ℕ} (I : Mat_100 fun _ : Fin N × Fin N => m + 1) (i : Fin N) :
    exists_ring_maps_with_nilpotent_images p I (i, i) ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩ +
      Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I := by
  set v₀ : RelationTerm (fun _ : Fin N × Fin N => m + 1) := ⟨((i, i), 0), Nat.succ_pos m⟩
  have hv₀ : ∑ v, (if v = v₀ then I v else 0) = I v₀ := by simp
  unfold exists_ring_maps_with_nilpotent_images
  rw [wei_101, wei_101, ← hv₀, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with h he
  · subst he
    simp [v₀]
  · have hl : v.1.2 ≠ 0 := by
      intro h0
      exact he (Subtype.ext (Prod.ext h h0))
    have : p ^ v.1.2 ≤ v.1.2 * p ^ v.1.2 :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hl)
    simpa using Nat.mul_le_mul_left (I v) this
  · simp
  · simp

private lemma card_fin_tail_le (N j : ℕ) :
    (univ.filter fun r : Fin N => j ≤ r.val).card ≤ N - j := by
  calc (univ.filter fun r : Fin N => j ≤ r.val).card
      = ((univ.filter fun r : Fin N => j ≤ r.val).map Fin.valEmbedding).card :=
        (card_map _).symm
    _ ≤ (Finset.Ico j N).card := by
        refine card_le_card fun x hx => ?_
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact Finset.mem_Ico.2 ⟨ha, a.isLt⟩
    _ = N - j := Nat.card_Ico _ _

private lemma row_101 {N j : ℕ} (t : Fin N → Fin N → ℕ) (P y' : ℕ)
    (ht : ∀ r k, k < r → t r k = 0) (height_bihomogeneous_le : ∀ r, ∑ k, t r k ≤ P)
    (hcol : ∀ k, ∑ r, t r k ≤ P)
    (h_le_3987 : (N - j) * P ≤ ∑ r : Fin N with j ≤ r.val, ∑ k, t r k + y')
    (i : Fin N) (hi : j ≤ i.val) : P ≤ t i i + y' := by
  set S := univ.filter fun r : Fin N => j ≤ r.val with h_loc_17124
  set reduction_parameter_condition := univ.filter fun r : Fin N => i < r with h_arg_6304
  set Moc_103 := S.filter fun r => r < i with h_arg_8834
  have hiS : i ∈ S := by simp [S, hi]
  have h_loc_8176 : i ∉ reduction_parameter_condition := by simp [reduction_parameter_condition]
  have h_loc_14086 : S.erase i = Moc_103 ∪ reduction_parameter_condition := by
    ext r
    simp only [S, Moc_103, reduction_parameter_condition, mem_erase, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨eva_108, hr⟩
      rcases lt_or_gt_of_ne eva_108 with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr h
    · rintro (⟨hr, h⟩ | h)
      · exact ⟨ne_of_lt h, hr⟩
      · exact ⟨ne_of_gt h, le_trans hi (le_of_lt (Fin.lt_def.1 h))⟩
  have hdisj : Disjoint Moc_103 reduction_parameter_condition := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    simp only [Moc_103, reduction_parameter_condition, mem_filter, mem_univ, true_and] at hr hr'
    exact absurd (lt_trans hr.2 hr') (lt_irrefl r)
  have h_loc_14563 : ∑ k, t i k = t i i + ∑ k ∈ reduction_parameter_condition, t i k := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    congr 1
    refine (Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
    · simp only [reduction_parameter_condition, mem_filter, mem_univ, true_and] at hk
      exact mem_erase.2 ⟨ne_of_gt hk, mem_univ k⟩
    · simp only [reduction_parameter_condition, mem_filter, mem_univ, true_and, not_lt] at hk'
      exact ht i k (lt_of_le_of_ne hk' (ne_of_mem_erase hk))
  have h_mem_1246 : ∀ r ∈ reduction_parameter_condition, ∑ k, t r k = ∑ k ∈ reduction_parameter_condition, t r k := by
    intro r hr
    simp only [reduction_parameter_condition, mem_filter, mem_univ, true_and] at hr
    refine (Finset.sum_subset (subset_univ _) fun k _ hk => ?_).symm
    simp only [reduction_parameter_condition, mem_filter, mem_univ, true_and, not_lt] at hk
    exact ht r k (lt_of_le_of_lt hk hr)
  have hcols : ∑ k ∈ reduction_parameter_condition, t i k + ∑ r ∈ reduction_parameter_condition, ∑ k, t r k ≤ reduction_parameter_condition.card * P := by
    rw [sum_congr rfl h_mem_1246]
    calc ∑ k ∈ reduction_parameter_condition, t i k + ∑ r ∈ reduction_parameter_condition, ∑ k ∈ reduction_parameter_condition, t r k
        = ∑ r ∈ insert i reduction_parameter_condition, ∑ k ∈ reduction_parameter_condition, t r k := by rw [sum_insert h_loc_8176]
      _ ≤ ∑ r, ∑ k ∈ reduction_parameter_condition, t r k :=
          sum_le_sum_of_subset (subset_univ _)
      _ = ∑ k ∈ reduction_parameter_condition, ∑ r, t r k := sum_comm
      _ ≤ ∑ _k ∈ reduction_parameter_condition, P := sum_le_sum fun k _ => hcol k
      _ = reduction_parameter_condition.card * P := by rw [sum_const, smul_eq_mul]
  have hlo : ∑ r ∈ Moc_103, ∑ k, t r k ≤ Moc_103.card * P := by
    calc ∑ r ∈ Moc_103, ∑ k, t r k ≤ ∑ _r ∈ Moc_103, P := sum_le_sum fun r _ => height_bihomogeneous_le r
      _ = Moc_103.card * P := by rw [sum_const, smul_eq_mul]
  have hsplit : ∑ r ∈ S, ∑ k, t r k =
      ∑ k, t i k + (∑ r ∈ Moc_103, ∑ k, t r k + ∑ r ∈ reduction_parameter_condition, ∑ k, t r k) := by
    rw [← add_sum_erase _ _ hiS, h_loc_14086, sum_union hdisj]
  have hcard : Moc_103.card + reduction_parameter_condition.card + 1 ≤ N - j := by
    have h1 := card_fin_tail_le N j
    have h2 := card_erase_add_one hiS
    rw [h_loc_14086, card_union_of_disjoint hdisj] at h2
    rw [← h_loc_17124] at h1
    omega
  have hmul : (Moc_103.card + reduction_parameter_condition.card + 1) * P ≤ (N - j) * P := Nat.mul_le_mul_right P hcard
  rw [hsplit, h_loc_14563] at h_le_3987
  nlinarith

theorem prime_exponent_estimate : diagonal_index_lower_bound := by
  intro p _ m N j T y I hsupp hW height_bihomogeneous_le hcol h_le_3987 i hi
  have key : T * p ^ m ≤ exists_ring_maps_with_nilpotent_images p I (i, i) + y * p ^ m :=
    row_101 (fun r k => exists_ring_maps_with_nilpotent_images p I (r, k)) (T * p ^ m) (y * p ^ m)
    (fun r k h => ref_100 I hsupp h) height_bihomogeneous_le hcol (by rw [← mul_assoc]; exact h_le_3987) i hi
  have hd := dia_100 (p := p) I i
  rw [Nat.sub_mul, Nat.sub_mul, one_mul, mul_assoc]
  omega

end w_arith.FixedDegree_1

end

namespace w_arith.FixedDegree_1

theorem prime_support_bound_of_compact_estimate (diagonal : diagonal_index_lower_bound) (quotient : scaled_witt_coeff_mem_evaluation_submodule)
    (monomial : polynomial_embedding_condition) (holomorphic_family_compact_estimate : polynomial_height_condition_5) : phase_action_polynomial_atlas_condition :=
  holomorphic_family_compact_estimate diagonal (monomial quotient)

theorem polynomial_atlas_condition_holds_2 : phase_action_polynomial_atlas_condition :=
  prime_support_bound_of_compact_estimate prime_exponent_estimate prime_field_condition_holds_1 monomial_estimate polynomial_weight_condition_holds

end w_arith.FixedDegree_1
