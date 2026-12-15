module
public import P.WittCoordinateRelations_M53833
public import P.ContDiffClmApplyOfContDiff_M69952
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual Polynomial IntermediateField
open scoped NNReal

namespace torus_place_compatibility

theorem nat_cast_le_one_of_nonarchimedean_2 (s : AbsoluteValueExtensionPoint) (N : ℕ) : s.v N ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    push_cast
    exact (s.v.map_add _ _).trans (max_le ih (by simp))

theorem valuation_prime_pow_sub_one (s : AbsoluteValueExtensionPoint) {n : ℕ} (hn : 0 < n) : s.v ((s.p ^ n - 1 : ℕ) : base_field) = 1 := by
  refine le_antisymm (nat_cast_le_one_of_nonarchimedean_2 s _) (not_lt.1 fun hlt => ?_)
  have hp1 : 1 ≤ s.p ^ n := Nat.one_le_pow _ _ s.prime.pos
  have hpn : s.v ((s.p ^ n : ℕ) : base_field) < 1 := by
    push_cast
    rw [map_pow]
    exact pow_lt_one₀ zero_le s.lt hn.ne'
  have h1 : (1 : base_field) = ((s.p ^ n : ℕ) : base_field) - ((s.p ^ n - 1 : ℕ) : base_field) := by
    rw [Nat.cast_sub hp1]
    ring
  have h2 := s.v.map_sub ((s.p ^ n : ℕ) : base_field) ((s.p ^ n - 1 : ℕ) : base_field)
  rw [← h1, map_one] at h2
  exact lt_irrefl _ (h2.trans_lt (max_lt hpn hlt))

def valuation_extension_set (s : AbsoluteValueExtensionPoint) : Set base_field := {d | ∃ n : ℕ, 0 < n ∧ d ^ s.p ^ n = d}

theorem compatible_subfield_closure (hF : WittCoordinateRelations) (s : AbsoluteValueExtensionPoint) : compatible_with_subfield s (Subfield.closure (valuation_extension_set s)) := by
  intro c hc
  obtain ⟨n, hn, hlt⟩ := (hF.dual_valuation_criterion s).2.1 c hc
  have hq : 1 < s.p ^ n := Nat.one_lt_pow hn.ne' s.prime.one_lt
  set P : base_field[X] := X ^ s.p ^ n - X with hP
  have h_loc_542 : P.Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hq
  have heval : c ^ s.p ^ n - c = (P.roots.map fun d => c - d).prod := by
    have h := (IsAlgClosed.splits P).eval_eq_prod_roots c
    rw [h_loc_542.leadingCoeff, one_mul] at h
    simpa [hP] using h
  by_contra szp_100
  push_neg at szp_100
  have has_independent_restrictions : ∀ d ∈ P.roots, 1 ≤ s.v (c - d) := fun d hd => szp_100 d (Subfield.subset_closure ⟨n, hn, by
      have h := (mem_roots h_loc_542.ne_zero).1 hd
      simpa [hP, sub_eq_zero] using h⟩)
  have h1 : 1 ≤ s.v (c ^ s.p ^ n - c) := by
    rw [heval, map_multiset_prod, Multiset.map_map]
    refine Multiset.one_le_prod_of_one_le fun x hx => ?_
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hx
    exact has_independent_restrictions d hd
  exact absurd hlt (not_lt.2 h1)

theorem prime_power_fiber_scaling_of_unit {F : Type} [Field F] [Algebra base_field F] {s : AbsoluteValueExtensionPoint} {v : Valuation F ℝ≥0} {K : Subfield F}
    {π : base_field} (wed_100 : ∀ c, v (algebraMap base_field F c) = s.v c) (hK : PrimePowerFiberScaling s v K π) {N : ℕ} (hN : 0 < N)
    (hN1 : s.v (N : base_field) = 1) {y : F} (hy : y ^ N = 1) :
    ∀ x ∈ (adjoin K {y}).toSubfield, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n := by
  obtain ⟨h_loc_12275, uniformizer_ne_zero_1, h_loc_6046, hdisc⟩ := hK
  have hvy : v y = 1 := by
    have h : v y ^ N = 1 := by rw [← map_pow, hy, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le hN.ne').1 h
  have hr0 : 0 < s.v π := (Valuation.pos_iff _).2 uniformizer_ne_zero_1
  have key : ∀ r : K[X], aeval y r ≠ 0 → ∃ n : ℤ, v (aeval y r) = s.v π ^ n := by
    intro r hr
    have hf : aeval y (X ^ N - 1 : F[X]) = 0 := by simp [hy]
    have hf' : v (aeval y (derivative (X ^ N - 1 : F[X]))) = 1 := by
      rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, map_mul, aeval_C, map_pow, aeval_X,
        map_mul, map_pow, hvy, one_pow, mul_one]
      rw [show algebraMap F F (N : F) = algebraMap base_field F (N : base_field) by simp, wed_100, hN1]
    have hfc : ∀ i, v (algebraMap F F ((X ^ N - 1 : F[X]).coeff i)) ≤ 1 := by
      intro i
      rw [coeff_sub, coeff_X_pow, coeff_one]
      split_ifs <;> simp
    have hfK : ∀ i, (X ^ N - 1 : F[X]).coeff i ∈ K := by
      intro i
      rw [coeff_sub, coeff_X_pow, coeff_one]
      exact sub_mem (by split_ifs <;> simp) (by split_ifs <;> simp)
    have h_le_8713 : ∀ i, (r.map (algebraMap K F)).coeff i ∈ K := fun i => by
      rw [coeff_map]
      exact (r.coeff i).2
    have hc : aeval y (r.map (algebraMap K F)) ≠ 0 := by
      rwa [aeval_map_algebraMap]
    obtain ⟨m, n, α, β, -, hα, hβ, e⟩ := valuation_polynomial_approximation v y (E := F) hf hf' hfc hvy.le
      (K₀ := K) hfK (ϖ := algebraMap base_field F π) h_loc_12275 (by simpa [wed_100] using hr0) (by simpa [wed_100] using h_loc_6046)
      (fun x hx hx0 => by
        obtain ⟨k, hk⟩ := hdisc x hx hx0
        exact ⟨k, by simpa [wed_100] using hk⟩) h_le_8713 hc
    rw [aeval_map_algebraMap] at e
    have h := congrArg v e
    simp only [map_mul, map_pow, hα, hβ, mul_one, Algebra.algebraMap_self, RingHom.id_apply, wed_100] at h
    refine ⟨(n : ℤ) - m, ?_⟩
    rw [zpow_sub₀ hr0.ne', zpow_natCast, zpow_natCast, ← h, mul_div_cancel_left₀ _ (pow_ne_zero _ hr0.ne')]
  intro x hx hx0
  rw [IntermediateField.mem_toSubfield, mem_adjoin_simple_iff] at hx
  obtain ⟨a, b, rfl⟩ := hx
  have ha : aeval y a ≠ 0 := fun h => hx0 (by rw [h, zero_div])
  have hb : aeval y b ≠ 0 := fun h => hx0 (by rw [h, div_zero])
  obtain ⟨i, hi⟩ := key a ha
  obtain ⟨j, hj⟩ := key b hb
  exact ⟨i - j, by rw [map_div₀, hi, hj, zpow_sub₀ hr0.ne']⟩

def extension_growth (s : AbsoluteValueExtensionPoint) (n : ℕ) : ℕ := s.p ^ (n + 1).factorial - 1

theorem extension_weight_pos (s : AbsoluteValueExtensionPoint) (n : ℕ) : 0 < extension_growth s n :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.factorial_pos _).ne' s.prime.one_lt)

theorem pow_sub_one_dvd_multiple (p k m : ℕ) : p ^ k - 1 ∣ p ^ (k * m) - 1 := by
  simpa only [one_pow, pow_mul] using Nat.sub_dvd_pow_sub_pow (p ^ k) 1 m

end torus_place_compatibility

open torus_place_compatibility in
public theorem exists_adic_valuation : has_adic_valuation := by
  intro hF s
  refine ⟨Subfield.closure (valuation_extension_set s), compatible_subfield_closure hF s, fun F _ _ v K π wed_100 hK => ?_⟩
  classical
  have hprim : ∀ n : ℕ, ∃ ξ : base_field, IsPrimitiveRoot ξ (extension_growth s n) := fun n => by
    haveI : NeZero ((extension_growth s n : ℕ) : base_field) := ⟨Nat.cast_ne_zero.2 (extension_weight_pos s n).ne'⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot base_field (extension_growth s n)
  choose ξ hξ using hprim
  have ten_101 : ∀ n (d : base_field), d ^ extension_growth s n = 1 → ∃ i, ξ n ^ i = d := fun n d hd => by
    haveI : NeZero (extension_growth s n) := ⟨(extension_weight_pos s n).ne'⟩
    obtain ⟨i, -, hi⟩ := (hξ n).eq_pow_of_pow_eq_one hd
    exact ⟨i, hi⟩
  let T : ℕ → Subfield F := fun n => (adjoin K {algebraMap base_field F (ξ n)}).toSubfield
  have hT : ∀ n (d : base_field), d ^ extension_growth s n = 1 → algebraMap base_field F d ∈ T n := fun n d hd => by
    obtain ⟨i, rfl⟩ := ten_101 n d hd
    rw [map_pow]
    exact pow_mem (subset_adjoin K _ (Set.mem_singleton _)) i
  have hmono : Monotone T := by
    refine monotone_nat_of_le_succ fun n => ?_
    have hdvd : extension_growth s n ∣ extension_growth s (n + 1) := by
      have h := pow_sub_one_dvd_multiple s.p (n + 1).factorial (n + 2)
      rwa [mul_comm, ← Nat.factorial_succ] at h
    have hmem : algebraMap base_field F (ξ n) ∈ adjoin K {algebraMap base_field F (ξ (n + 1))} := by
      obtain ⟨k, hk⟩ := hdvd
      exact hT (n + 1) (ξ n) (by rw [hk, pow_mul, (hξ n).pow_eq_one, one_pow])
    intro x hx
    exact adjoin_simple_le_iff.2 hmem hx
  have hdir : Directed (· ≤ ·) T := hmono.directed_le
  have hK0 : ∀ x ∈ K, x ∈ T 0 := fun x hx => by
    change x ∈ adjoin K _
    exact IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : K)
  have hroots : Subfield.closure (valuation_extension_set s) ≤ (⨆ n, T n).comap (algebraMap base_field F) := by
    rw [Subfield.closure_le]
    rintro d ⟨k, hk, hd⟩
    change algebraMap base_field F d ∈ ⨆ n, T n
    rw [Subfield.mem_iSup_of_directed hdir]
    by_cases has_matrix_derivative_at_ratio : d = 0
    · exact ⟨0, by rw [has_matrix_derivative_at_ratio, map_zero]; exact zero_mem _⟩
    refine ⟨k - 1, hT (k - 1) d ?_⟩
    have val_151 : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have hdvd : s.p ^ k - 1 ∣ extension_growth s (k - 1) := by
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hk le_rfl
      unfold extension_growth
      rw [val_151, hm]
      exact pow_sub_one_dvd_multiple s.p k m
    have bounded_field_representation_one : d ^ (s.p ^ k - 1) = 1 := by
      have hp1 : 1 ≤ s.p ^ k := Nat.one_le_pow _ _ s.prime.pos
      have h : d * d ^ (s.p ^ k - 1) = d * 1 := by
        rw [mul_one, ← pow_succ', Nat.sub_add_cancel hp1, hd]
      exact mul_left_cancel₀ has_matrix_derivative_at_ratio h
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, pow_mul, bounded_field_representation_one, one_pow]
  have nonvanishing_on_closed_ball_of_frequently : Subfield.closure ((K : Set F) ∪ algebraMap base_field F '' Subfield.closure (valuation_extension_set s)) ≤
      ⨆ n, T n := by
    rw [Subfield.closure_le]
    rintro x (hx | ⟨d, hd, rfl⟩)
    · exact (le_iSup T 0) (hK0 x hx)
    · exact hroots hd
  refine ⟨Subfield.subset_closure (Or.inl hK.1), hK.2.1, hK.2.2.1, fun x hx hx0 => ?_⟩
  obtain ⟨n, hn⟩ := (Subfield.mem_iSup_of_directed hdir).1 (nonvanishing_on_closed_ball_of_frequently hx)
  exact prime_power_fiber_scaling_of_unit wed_100 hK (extension_weight_pos s n) (valuation_prime_pow_sub_one s (Nat.factorial_pos _))
    (by rw [← map_pow, (hξ n).pow_eq_one, map_one]) x hn hx0

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
