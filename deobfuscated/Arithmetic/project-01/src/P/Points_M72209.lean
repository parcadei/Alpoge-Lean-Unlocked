import Mathlib
import P.ContDiffAtComplexLinearApply_M25018
import P.IteratedPartialDerivativeEqIterateTail_M59773
import P.AevalAlongAffineLine_M52925
import P.HalfCharacteristicMemLevel_M09811

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialMap

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z

noncomputable section

section PowerSeries

variable {m : ℕ}

def rational_matrix_denominator_bound_1 (f : MvPowerSeries (Fin m) ℂ) (j : ℕ) : MvPowerSeries (Fin m) ℂ :=
  fun d => if ∀ i : Fin m, (i : ℕ) < j → d i = 0 then f d else 0

theorem truncate_variables_zero (f : MvPowerSeries (Fin m) ℂ) : rational_matrix_denominator_bound_1 f 0 = f := by
  funext d
  simp [rational_matrix_denominator_bound_1]

theorem truncate_variables_all_eq_zero (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ power_series_ideal_1 m) : rational_matrix_denominator_bound_1 f m = 0 := by
  funext d
  simp only [rational_matrix_denominator_bound_1]
  split_ifs with hd
  · have : d = 0 := by
      ext i
      exact hd i i.2
    subst this
    have := hf
    simp only [power_series_ideal_1, RingHom.mem_ker] at this
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff] at this
    exact this
  · rfl

theorem variable_dvd_truncation_sub (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) :
    MvPowerSeries.X j ∣ rational_matrix_denominator_bound_1 f j - rational_matrix_denominator_bound_1 f (j + 1) := by
  rw [MvPowerSeries.X_dvd_iff]
  intro d hd
  rw [map_sub, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
  simp only [rational_matrix_denominator_bound_1]
  have e : (∀ i : Fin m, (i : ℕ) < j → d i = 0) ↔ (∀ i : Fin m, (i : ℕ) < j + 1 → d i = 0) := by
    constructor
    · intro h i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact h i hi
      · rw [show i = j from Fin.ext hi]
        exact hd
    · intro h i hi
      exact h i (by omega)
  by_cases h1 : ∀ i : Fin m, (i : ℕ) < j → d i = 0
  · rw [if_pos h1, if_pos (e.mp h1), sub_self]
  · rw [if_neg h1, if_neg (fun h => h1 (e.mpr h)), sub_self]

theorem coeff_single_variable_mul (j : Fin m) (q : MvPowerSeries (Fin m) ℂ) :
    MvPowerSeries.coeff (Finsupp.single j 1) (MvPowerSeries.X j * q) =
      MvPowerSeries.constantCoeff q := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
    MvPowerSeries.coeff_zero_eq_constantCoeff]

theorem exists_sum_variables_mul (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ power_series_ideal_1 m) :
    ∃ q : Fin m → MvPowerSeries (Fin m) ℂ, f = ∑ j, MvPowerSeries.X j * q j ∧
      ∀ j, MvPowerSeries.constantCoeff (q j) = MvPowerSeries.coeff (Finsupp.single j 1) f := by
  choose q hq using fun j : Fin m => variable_dvd_truncation_sub f j
  refine ⟨q, ?_, fun j => ?_⟩
  · have h1 : ∑ j : Fin m, MvPowerSeries.X j * q j = ∑ j : Fin m, (rational_matrix_denominator_bound_1 f j - rational_matrix_denominator_bound_1 f (j + 1)) :=
      Finset.sum_congr rfl fun j _ => (hq j).symm
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => rational_matrix_denominator_bound_1 f j - rational_matrix_denominator_bound_1 f (j + 1)) m,
      Finset.sum_range_sub', truncate_variables_zero, truncate_variables_all_eq_zero f hf, sub_zero]
  · rw [← coeff_single_variable_mul, ← hq j, map_sub, MvPowerSeries.coeff_apply,
      MvPowerSeries.coeff_apply]
    simp only [rational_matrix_denominator_bound_1]
    have h1 : ∀ i : Fin m, (i : ℕ) < j → (Finsupp.single j 1 : Fin m →₀ ℕ) i = 0 := by
      intro i hi
      rw [Finsupp.single_apply, if_neg]
      intro e
      rw [e] at hi
      exact lt_irrefl _ hi
    have h2 : ¬ ∀ i : Fin m, (i : ℕ) < j + 1 → (Finsupp.single j 1 : Fin m →₀ ℕ) i = 0 := by
      intro h
      have := h j (Nat.lt_succ_self _)
      simp at this
    rw [if_pos h1, if_neg h2, sub_zero, MvPowerSeries.coeff_apply]

theorem variable_mem_power_series_ideal (j : Fin m) : (MvPowerSeries.X j : MvPowerSeries (Fin m) ℂ) ∈ power_series_ideal_1 m := by
  simp [power_series_ideal_1, RingHom.mem_ker, MvPowerSeries.constantCoeff_X]

theorem mem_ideal_sq_of_linear_coeff_zero (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ power_series_ideal_1 m)
    (coefficient_linear_map_3 : ∀ j, MvPowerSeries.coeff (Finsupp.single j 1) f = 0) : f ∈ power_series_ideal_1 m ^ 2 := by
  obtain ⟨q, rfl, hq⟩ := exists_sum_variables_mul f hf
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [pow_two]
  refine Ideal.mul_mem_mul (variable_mem_power_series_ideal j) ?_
  simp only [power_series_ideal_1, RingHom.mem_ker]
  rw [hq j, coefficient_linear_map_3 j]

theorem ideal_le_sup_pow_of_le_sup_sq (H : Ideal (MvPowerSeries (Fin m) ℂ)) (h2 : power_series_ideal_1 m ≤ H ⊔ power_series_ideal_1 m ^ 2) :
    ∀ k : ℕ, power_series_ideal_1 m ≤ H ⊔ power_series_ideal_1 m ^ k := by
  intro k
  induction k with
  | zero => rw [pow_zero, Ideal.one_eq_top, sup_top_eq]; exact le_top
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [pow_one]
      exact le_sup_right
    calc power_series_ideal_1 m ≤ H ⊔ power_series_ideal_1 m ^ 2 := h2
      _ = H ⊔ power_series_ideal_1 m * power_series_ideal_1 m := by rw [pow_two]
      _ ≤ H ⊔ power_series_ideal_1 m * (H ⊔ power_series_ideal_1 m ^ k) := sup_le_sup_left (Ideal.mul_mono_right ih) _
      _ = H ⊔ (power_series_ideal_1 m * H ⊔ power_series_ideal_1 m * power_series_ideal_1 m ^ k) := by rw [Ideal.mul_sup]
      _ ≤ H ⊔ power_series_ideal_1 m ^ (k + 1) := by
        refine sup_le le_sup_left (sup_le ?_ ?_)
        · exact le_sup_of_le_left Ideal.mul_le_right
        · rw [← pow_succ']
          exact le_sup_right

end PowerSeries

section Ideals

variable {R : Type} [CommRing R]

theorem sup_pow_add_le (H B : Ideal R) : ∀ N : ℕ, 1 ≤ N → (H ⊔ B) ^ N ≤ H ^ N ⊔ B := by
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp
    calc (H ⊔ B) ^ (N + 1) = (H ⊔ B) ^ N * (H ⊔ B) := pow_succ _ _
      _ ≤ (H ^ N ⊔ B) * (H ⊔ B) := Ideal.mul_mono_left (ih h0)
      _ ≤ H ^ (N + 1) ⊔ B := by
        rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup, ← pow_succ]
        exact sup_le (sup_le le_sup_left (le_sup_of_le_right Ideal.mul_le_right))
          (le_sup_of_le_right (sup_le Ideal.mul_le_left Ideal.mul_le_left))

open Pointwise in
theorem span_pow_le_span_powers {ι : Type} [Fintype ι] [DecidableEq ι] (hh : ι → R) (c n : ℕ) (hc : 1 ≤ c)
    (hn : Fintype.card ι * (c - 1) < n) :
    Ideal.span (Set.range hh) ^ n ≤ Ideal.span (Set.range fun i => hh i ^ c) := by
  have e : Ideal.span (Set.range hh) ^ n = Submodule.span R (Set.range hh ^ n) :=
    Submodule.span_pow _ n
  rw [e]
  refine Submodule.span_le.mpr ?_
  intro a ha
  obtain ⟨f, rfl⟩ := Set.mem_pow.mp ha
  have hf : ∀ x : Fin n, ∃ y, hh y = (f x : R) := fun x => (f x).2
  choose g hg using hf
  rw [List.prod_ofFn]
  have e2 : ∏ x : Fin n, (f x : R) = ∏ x : Fin n, hh (g x) :=
    Finset.prod_congr rfl fun x _ => (hg x).symm
  rw [e2]
  have hcard : Fintype.card ι * (c - 1) < Fintype.card (Fin n) := by simpa using hn
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g hcard
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x => g x = y)]
  have spe_100 : ∏ x ∈ Finset.univ.filter (fun x => g x = y), hh (g x) =
      hh y ^ (Finset.univ.filter (fun x => g x = y)).card := by
    rw [Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.prod_const]
  rw [spe_100]
  have finite_prime_condition_of_max_valuation_diff : hh y ^ (Finset.univ.filter (fun x => g x = y)).card =
      hh y ^ c * hh y ^ ((Finset.univ.filter (fun x => g x = y)).card - c) := by
    rw [← pow_add]
    congr 1
    omega
  rw [finite_prime_condition_of_max_valuation_diff, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨y, rfl⟩)

end Ideals

section Exp

variable {l : ℂ} (Λ : PeriodPairCorrespondence l) {m : ℕ} (u : Fin m → Fin 4 → ℂ)

theorem iterate_zero_derivations_apply (L : List (Fin m)) (b : GeneratedDegreeBound) :
    (L.foldr (fun j g => (⇑(Λ.exists_monic_division_degree_bound (u j)))^[(0 : Fin m →₀ ℕ) j] ∘ g) id) b = b := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.foldr_cons, Function.comp_apply, ih, Finsupp.coe_zero, Pi.zero_apply,
      Function.iterate_zero, id]

theorem single_index_action_apply (k : Fin m) (L : List (Fin m)) (hL : L.Nodup) (b : GeneratedDegreeBound) :
    (L.foldr (fun j g => (⇑(Λ.exists_monic_division_degree_bound (u j)))^[(Finsupp.single k 1 : Fin m →₀ ℕ) j] ∘ g) id) b =
      if k ∈ L then Λ.exists_monic_division_degree_bound (u k) b else b := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.foldr_cons, Function.comp_apply, ih (List.nodup_cons.mp hL).2]
    by_cases hjk : j = k
    · subst hjk
      have hk : j ∉ L := (List.nodup_cons.mp hL).1
      rw [if_neg hk, if_pos List.mem_cons_self, Finsupp.single_eq_same, Function.iterate_one]
    · have h0 : (Finsupp.single k 1 : Fin m →₀ ℕ) j = 0 := by
        rw [Finsupp.single_apply, if_neg (Ne.symm hjk)]
      rw [h0, Function.iterate_zero, id]
      by_cases h_le_3510 : k ∈ L
      · rw [if_pos h_le_3510, if_pos (List.mem_cons_of_mem _ h_le_3510)]
      · rw [if_neg h_le_3510, if_neg]
        intro hk
        rcases List.mem_cons.mp hk with hk | hk
        · exact hjk hk.symm
        · exact h_le_3510 hk

theorem period_series_eq_aeval (w : Fin 4 → ℂ) (b : GeneratedDegreeBound) :
    MvPowerSeries.constantCoeff (series_of_degree_bound Λ u w b) = MvPolynomial.aeval (Λ.exists_bounded_degree_map w) b := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_apply]
  simp only [series_of_degree_bound, derivation_taylor_series_2, iterated_partial_derivative_1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [iterate_zero_derivations_apply]
  simp

theorem series_derivative_aeval (w : Fin 4 → ℂ) (b : GeneratedDegreeBound) (k : Fin m) :
    MvPowerSeries.coeff (Finsupp.single k 1) (series_of_degree_bound Λ u w b) =
      MvPolynomial.aeval (Λ.exists_bounded_degree_map w) (Λ.exists_monic_division_degree_bound (u k) b) := by
  rw [MvPowerSeries.coeff_apply]
  simp only [series_of_degree_bound, derivation_taylor_series_2, iterated_partial_derivative_1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [single_index_action_apply Λ u k _ (List.nodup_finRange m), if_pos (List.mem_finRange k)]
  have : ∏ j : Fin m, (((Finsupp.single k 1 : Fin m →₀ ℕ) j).factorial : ℂ) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [this, inv_one, one_mul]

theorem series_of_degree_bound_mul_pow (w : Fin 4 → ℂ) (a b : GeneratedDegreeBound) (c : ℕ) :
    series_of_degree_bound Λ u w (a * b ^ c) = series_of_degree_bound Λ u w a * series_of_degree_bound Λ u w b ^ c := by
  show MatrixSubspaces_2.derivation_taylor_hom_1 _ _ (a * b ^ c) =
    MatrixSubspaces_2.derivation_taylor_hom_1 _ _ a * MatrixSubspaces_2.derivation_taylor_hom_1 _ _ b ^ c
  rw [map_mul, map_pow]

end Exp

section Points

variable {l : ℂ} (Λ : PeriodPairCorrespondence l)

theorem period_map_cast_add (z : Fin 4 → ℂ) (i : Fin 4) : Λ.exists_bounded_degree_map z (Fin.castAdd 4 i) = Λ.period_coordinate_eq_ratio i (z i) := by
  unfold PeriodPairCorrespondence.exists_bounded_degree_map
  exact Fin.addCases_left _

theorem bounded_degree_map_nat_add (z : Fin 4 → ℂ) (i : Fin 4) : Λ.exists_bounded_degree_map z (Fin.natAdd 4 i) = Λ.weierstrass_function_component i (z i) := by
  unfold PeriodPairCorrespondence.exists_bounded_degree_map
  exact Fin.addCases_right _

theorem period_coordinate_add_lattice (i : Fin 4) (x t : ℂ) (ht : t ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice) :
    Λ.period_coordinate_eq_ratio i (x + t) = Λ.period_coordinate_eq_ratio i x := by
  simp only [PeriodPairCorrespondence.period_coordinate_eq_ratio]
  rw [PeriodPair.weierstrassP_add_coe (Λ.eval_sum_elim_eq_algebra_map_mul i) x ⟨t, ht⟩]

theorem component_nat_degree_bounds (hinj : small_range_polynomial_system_hypothesis) (L : PeriodPair) (a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b) :
    a - b ∈ L.lattice ∨ a + b ∈ L.lattice := by
  have h1 := L.derivWeierstrassP_sq a ha
  have h2 := L.derivWeierstrassP_sq b hb
  rw [hab] at h1
  have : (PeriodPair.derivWeierstrassP L a - PeriodPair.derivWeierstrassP L b) *
      (PeriodPair.derivWeierstrassP L a + PeriodPair.derivWeierstrassP L b) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (hinj L a b ha hb hab (by linear_combination h))
  · right
    have hnb : -b ∉ L.lattice := fun hh => hb (by simpa using L.lattice.neg_mem hh)
    have := hinj L a (-b) ha hnb (by rw [L.weierstrassP_neg]; exact hab)
      (by rw [L.derivWeierstrassP_neg]; linear_combination h)
    simpa using this

def valuation_test_family (v γ p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (i : Fin 4) : Finset ℂ :=
  insert (-v i) (insert (γ i + p1 i)
    (Γ.image (fun g => γ i - g i) ∪ Γ.image (fun g => 2 * p1 i + γ i + g i)))

variable (p : Ideal GeneratedDegreeBound) {J : Finset (Fin 4)} (h : IsCompl (coordinate_subspace J) (Stab Λ p))
  (Γ : Finset (Fin 4 → ℂ)) (p1 γ la : Fin 4 → ℂ)

theorem component_projection_of_lie_embedding (hV0 : ∀ (i : Fin 4) (c : ℂ), definable_exists_coordinates i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.CompatibleLieEmbedding, proj h la = g) (hG : GeneralPosition_1 Λ p J Γ p1) (hla : la ∈ Λ.CompatibleLieEmbedding)
    (hγ : proj h la = γ) (i : Fin 4) (t : ℂ) (ht : t ∈ valuation_test_family (la - γ) γ p1 Γ i)
    (hφ : definable_exists_coordinates i - MvPolynomial.C (Λ.period_coordinate_eq_ratio i t) ∈ p) : t ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice := by
  have hw := hV0 i _ hφ
  have h_loc_3002 : ∀ g ∈ Γ, g i ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice := by
    intro g hg
    obtain ⟨la', h_exists_168, rfl⟩ := hΓ g hg
    have h0 := hw _ (proj_mem_and_sub_mem h la').2
    rw [Pi.sub_apply, sub_eq_zero] at h0
    rw [← h0]
    exact h_exists_168 i (Set.mem_univ i)
  have height_cons_one_le_sum : (la - γ) i = 0 := hw _ (by rw [← hγ]; exact (proj_mem_and_sub_mem h la).2)
  have h_mem_209 : γ i ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice := by
    rw [Pi.sub_apply, sub_eq_zero] at height_cons_one_le_sum
    rw [← height_cons_one_le_sum]
    exact hla i (Set.mem_univ i)
  have hp1 : i ∉ J → p1 i = 0 := fun hi => hG.1 i hi
  simp only [valuation_test_family, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at ht
  rcases ht with rfl | rfl | ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
  · rw [height_cons_one_le_sum, neg_zero]
    exact (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice.zero_mem
  · by_cases hi : i ∈ J
    · exfalso
      apply ((hG.2 i hi).2 _ hφ).2.1
      rw [add_comm, period_coordinate_add_lattice Λ i _ _ h_mem_209]
    · rw [hp1 hi, add_zero]
      exact h_mem_209
  · exact (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice.sub_mem h_mem_209 (h_loc_3002 g hg)
  · by_cases hi : i ∈ J
    · exfalso
      apply ((hG.2 i hi).2 _ hφ).2.2
      rw [add_assoc, period_coordinate_add_lattice Λ i _ _ ((Λ.eval_sum_elim_eq_algebra_map_mul i).lattice.add_mem h_mem_209 (h_loc_3002 g hg))]
    · rw [hp1 hi, mul_zero, zero_add]
      exact (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice.add_mem h_mem_209 (h_loc_3002 g hg)

open Classical in
def factorial_mem_prime_of_log_norm_bound (i : Fin 4) (t : ℂ) : GeneratedDegreeBound :=
  if definable_exists_coordinates i - MvPolynomial.C (Λ.period_coordinate_eq_ratio i t) ∈ p then 1 else definable_exists_coordinates i - MvPolynomial.C (Λ.period_coordinate_eq_ratio i t)

def component_mul_projection_apply : GeneratedDegreeBound := ∏ i : Fin 4, ∏ t ∈ valuation_test_family (la - γ) γ p1 Γ i, factorial_mem_prime_of_log_norm_bound Λ p i t

theorem component_mul_projection_not_mem_prime [p.IsPrime] : component_mul_projection_apply Λ p Γ p1 γ la ∉ p := by
  intro hmem
  obtain ⟨i, _, hi⟩ := (Ideal.IsPrime.prod_mem_iff).mp hmem
  obtain ⟨t, _, ht⟩ := (Ideal.IsPrime.prod_mem_iff).mp hi
  unfold factorial_mem_prime_of_log_norm_bound at ht
  split_ifs at ht with h1
  · exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr ht)
  · exact h1 ht

theorem projection_of_general_position (hV0 : ∀ (i : Fin 4) (c : ℂ), definable_exists_coordinates i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.CompatibleLieEmbedding, proj h la = g) (hG : GeneralPosition_1 Λ p J Γ p1) (hla : la ∈ Λ.CompatibleLieEmbedding)
    (hγ : proj h la = γ) (P : Fin 8 → ℂ) (hP : MvPolynomial.aeval P (component_mul_projection_apply Λ p Γ p1 γ la) ≠ 0)
    (z' : Fin 4 → ℂ) (hz' : ∀ i, z' i ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice)
    (hx : ∀ i, Λ.period_coordinate_eq_ratio i (z' i) = P (Fin.castAdd 4 i)) :
    ∀ i, ∀ t ∈ valuation_test_family (la - γ) γ p1 Γ i, z' i - t ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice := by
  intro i t ht hmem
  unfold component_mul_projection_apply at hP
  rw [map_prod] at hP
  have h1 := (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ i)
  rw [map_prod] at h1
  have h2 := (Finset.prod_ne_zero_iff.mp h1) t ht
  unfold factorial_mem_prime_of_log_norm_bound at h2
  split_ifs at h2 with hφ
  · have h_le_2284 := component_projection_of_lie_embedding Λ p h Γ p1 γ la hV0 hΓ hG hla hγ i t ht hφ
    apply hz' i
    have := (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice.add_mem hmem h_le_2284
    rwa [sub_add_cancel] at this
  · apply h2
    have e1 : Λ.period_coordinate_eq_ratio i (z' i) = Λ.period_coordinate_eq_ratio i t := by
      have := period_coordinate_add_lattice Λ i t _ hmem
      rwa [add_sub_cancel] at this
    simp [definable_exists_coordinates, ← hx i, e1]

theorem lift (hon : period_growth_condition) (h_le_2740 : derivation_commutator_identity Λ ≤ p) (P : Fin 8 → ℂ)
    (hP : P ∈ MvPolynomial.zeroLocus ℂ p) :
    ∃ z' : Fin 4 → ℂ, (∀ i, z' i ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice) ∧ Λ.exists_bounded_degree_map z' = P := by
  have key : ∀ i : Fin 4, ∃ z : ℂ, z ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice ∧
      PeriodPair.weierstrassP (Λ.eval_sum_elim_eq_algebra_map_mul i) z = P (Fin.castAdd 4 i) + exists_adjoin_generator_smul_sq l / 3 ∧
      PeriodPair.derivWeierstrassP (Λ.eval_sum_elim_eq_algebra_map_mul i) z = 2 * P (Fin.natAdd 4 i) := by
    intro i
    have hc := (MvPolynomial.mem_zeroLocus_iff.mp hP) _ (h_le_2740 (Ideal.subset_span ⟨i, rfl⟩))
    simp only [map_sub, map_pow, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      AlgHom.commutes, integer_constraint_entry, definable_exists_coordinates, MvPolynomial.aeval_X, PeriodPairCorrespondence.trace_mul_nilpotent_eq_zero, eventually_cubic_difference_relation, Algebra.algebraMap_self,
      RingHom.id_apply] at hc
    exact hon (Λ.eval_sum_elim_eq_algebra_map_mul i) _ _ (by linear_combination 4 * hc)
  choose z' hz' using key
  refine ⟨z', fun i => (hz' i).1, ?_⟩
  funext k
  refine Fin.addCases (m := 4) (n := 4) (fun i => ?_) (fun i => ?_) k
  · rw [period_map_cast_add]
    simp only [PeriodPairCorrespondence.period_coordinate_eq_ratio, (hz' i).2.1]
    ring
  · rw [bounded_degree_map_nat_add]
    simp only [PeriodPairCorrespondence.weierstrass_function_component, (hz' i).2.2]
    ring

theorem not_mem_lattice_of_add_not_mem {L : PeriodPair} {y x : ℂ} (hx : x ∈ L.lattice) (hy : y + x ∉ L.lattice) :
    y ∉ L.lattice := fun h => hy (L.lattice.add_mem h hx)

theorem poi_100 (h_arg_8402 : small_range_polynomial_specialization_condition) (hinj : small_range_polynomial_system_hypothesis) (hon : period_growth_condition)
    (hV0 : ∀ (i : Fin 4) (c : ℂ), definable_exists_coordinates i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.CompatibleLieEmbedding, proj h la = g) (hG : GeneralPosition_1 Λ p J Γ p1) (h_le_2740 : derivation_commutator_identity Λ ≤ p)
    (hla : la ∈ Λ.CompatibleLieEmbedding) (hγ : proj h la = γ) (P : Fin 8 → ℂ)
    (hP : P ∈ MvPolynomial.zeroLocus ℂ p) (lie_bracket_eq_zero_of_ne : MvPolynomial.aeval P (component_mul_projection_apply Λ p Γ p1 γ la) ≠ 0) :
    ∃ z, SmallRangeSequence Λ p J Γ p1 z ∧ Λ.exists_bounded_degree_map (z + γ) = P := by
  obtain ⟨z', h_arg_5249, hψ⟩ := lift Λ p hon h_le_2740 P hP
  have hx : ∀ i, Λ.period_coordinate_eq_ratio i (z' i) = P (Fin.castAdd 4 i) := fun i => by rw [← hψ, period_map_cast_add]
  have hav := projection_of_general_position Λ p h Γ p1 γ la hV0 hΓ hG hla hγ P lie_bracket_eq_zero_of_ne z' h_arg_5249 hx
  have h_mem_39 : la - γ ∈ Stab Λ p := by rw [← hγ]; exact (proj_mem_and_sub_mem h la).2
  have h_mem_1448 : ∀ i, la i ∈ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice := fun i => hla i (Set.mem_univ i)
  have m1 : ∀ i, -(la - γ) i ∈ valuation_test_family (la - γ) γ p1 Γ i := fun i => Finset.mem_insert_self _ _
  have dot_product_singleton_words : ∀ i, γ i + p1 i ∈ valuation_test_family (la - γ) γ p1 Γ i :=
    fun i => Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have ad_cube_apply_eq_ad_apply : ∀ i, ∀ g ∈ Γ, γ i - g i ∈ valuation_test_family (la - γ) γ p1 Γ i := fun i g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)))
  have number_field_polynomial_data_2 : ∀ i, ∀ g ∈ Γ, 2 * p1 i + γ i + g i ∈ valuation_test_family (la - γ) γ p1 Γ i := fun i g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun g => 2 * p1 i + γ i + g i) hg)))
  have h_loc_4573 : admissible_complex_quadruple Λ (z' + (la - γ)) := by
    intro i hi
    apply hav i _ (m1 i)
    have : z' i - -(la - γ) i = (z' + (la - γ)) i := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact hi
  have h_mem_182 : z' ∈ integral_matrix_candidates Λ p := ⟨h_arg_5249, fun b hb => by
    rw [hψ]
    exact (MvPolynomial.mem_zeroLocus_iff.mp hP) b hb⟩
  have bounded_specialize_integer_variables := h_arg_8402 l Λ p z' (la - γ) h_mem_182 h_mem_39 h_loc_4573
  have specialize_integer_variables : z' - γ = (z' + (la - γ)) + -la := by abel
  have hfz : admissible_complex_quadruple Λ (z' - γ) := by
    intro i hi
    apply h_loc_4573 i
    have : (z' + (la - γ)) i = (z' - γ) i + la i := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice.add_mem hi (h_mem_1448 i)
  have hfp : admissible_complex_quadruple Λ (z' - γ - p1) := by
    intro i hi
    apply hav i _ (dot_product_singleton_words i)
    have : (z' - γ - p1) i = z' i - (γ i + p1 i) := by simp only [Pi.sub_apply]; ring
    rwa [this] at hi
  refine ⟨z' - γ, ⟨⟨hfz, fun b hb => ?_⟩, hfp, fun g hg => ⟨?_, fun i hi heq => ?_⟩⟩, by rw [sub_add_cancel]; exact hψ⟩
  · rw [specialize_integer_variables, periodic_lattice_map Λ _ _ (Λ.CompatibleLieEmbedding.neg_mem hla)]
    exact bounded_specialize_integer_variables.2 b hb
  · intro i hi
    apply hav i _ (ad_cube_apply_eq_ad_apply i g hg)
    have : (z' - γ + g) i = z' i - (γ i - g i) := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rwa [this] at hi
  · have ha : (z' - γ) i - p1 i ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice := by
      have := hfp i
      simpa only [Pi.sub_apply] using this
    have hb : p1 i + g i ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice := by
      intro hb
      apply (hG.2 i hi).1 g hg
      rw [two_mul]
      exact (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice.add_mem hb hb
    have hw : PeriodPair.weierstrassP (Λ.eval_sum_elim_eq_algebra_map_mul i) ((z' - γ) i - p1 i) =
        PeriodPair.weierstrassP (Λ.eval_sum_elim_eq_algebra_map_mul i) (p1 i + g i) := by
      simp only [PeriodPairCorrespondence.period_coordinate_eq_ratio] at heq
      linear_combination -heq
    rcases component_nat_degree_bounds hinj (Λ.eval_sum_elim_eq_algebra_map_mul i) _ _ ha hb hw with h1 | h1
    · apply hav i _ (number_field_polynomial_data_2 i g hg)
      have : (z' - γ) i - p1 i - (p1 i + g i) = z' i - (2 * p1 i + γ i + g i) := by
        simp only [Pi.sub_apply]; ring
      rwa [this] at h1
    · apply hav i _ (ad_cube_apply_eq_ad_apply i g hg)
      have : (z' - γ) i - p1 i + (p1 i + g i) = z' i - (γ i - g i) := by
        simp only [Pi.sub_apply]; ring
      rwa [this] at h1

theorem stabilizer_projection_criterion (h_arg_8402 : small_range_polynomial_specialization_condition) (hinj : small_range_polynomial_system_hypothesis) (hon : period_growth_condition) [hp : p.IsPrime]
    (hV0 : ∀ (i : Fin 4) (c : ℂ), definable_exists_coordinates i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.CompatibleLieEmbedding, proj h la = g) (hG : GeneralPosition_1 Λ p J Γ p1) (h_le_2740 : derivation_commutator_identity Λ ≤ p)
    (hla : la ∈ Λ.CompatibleLieEmbedding) (hγ : proj h la = γ) (e : GeneratedDegreeBound) (he : e ∉ p) (q : GeneratedDegreeBound)
    (hq : ∀ z, SmallRangeSequence Λ p J Γ p1 z → MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + γ)) e ≠ 0 →
      MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + γ)) q = 0) : q ∈ p := by
  have hmem : e * component_mul_projection_apply Λ p Γ p1 γ la * q ∈
      MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ p) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro P hP
    rw [map_mul, map_mul]
    by_cases h1 : MvPolynomial.aeval P (component_mul_projection_apply Λ p Γ p1 γ la) = 0
    · rw [h1, mul_zero, zero_mul]
    obtain ⟨z, hz, rfl⟩ := poi_100 Λ p h Γ p1 γ la h_arg_8402 hinj hon hV0 hΓ hG h_le_2740 hla hγ P hP h1
    by_cases h2 : MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + γ)) e = 0
    · rw [h2, zero_mul, zero_mul]
    · rw [hq z hz h2, mul_zero]
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hp.radical] at hmem
  rcases hp.mem_or_mem hmem with h1 | h1
  · rcases hp.mem_or_mem h1 with h2 | h2
    · exact absurd h2 he
    · exact absurd h2 (component_mul_projection_not_mem_prime Λ p Γ p1 γ la)
  · exact h1

theorem directional_operator_sum_smul {m : ℕ} (cc : Fin m → ℂ) (u : Fin m → Fin 4 → ℂ) (b : GeneratedDegreeBound) (s : Finset (Fin m)) :
    Λ.exists_monic_division_degree_bound (∑ j ∈ s, cc j • u j) b = ∑ j ∈ s, cc j • Λ.exists_monic_division_degree_bound (u j) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Z.relation_weight_eq_inv_prime]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Z.eventually_transform_add_1, Derivation.add_apply, Z.division_bound_smul,
      Derivation.smul_apply, ih]

end Points

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialMap

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.Z residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialMap

theorem polynomial_coefficient_estimate_8 : Z.polynomial_ideal_condition_2 := by
  intro hon hinj l Λ F n c p e J h Γ p1 m u hprime h_le_2740 h_le_8767 he hep _ hm hu hli hΓ hG γ h_arg_6987 k
  classical
  obtain ⟨la, hla, hγ⟩ := hΓ γ h_arg_6987
  have hV0 := weierstrass_polynomial_relation hinj l Λ p hprime h_le_2740
  have hc : 1 ≤ c := by
    by_contra hc0
    have h_le_6229 : c = 0 := by omega
    subst h_le_6229
    apply he
    apply h_le_8767
    apply hep
    rw [pow_zero, Ideal.one_eq_top, Ideal.mul_top]
    exact Ideal.mem_span_singleton_self e
  have K := stabilizer_projection_criterion Λ p h Γ p1 γ la weierstrass_polynomial_specialization_condition hinj hon hV0 hΓ hG h_le_2740 hla hγ e he
  let h_loc_10728 : Set (Fin m → ℂ) := {x | ∃ b z, b ∈ p ∧ SmallRangeSequence Λ p J Γ p1 z ∧
    MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + γ)) e ≠ 0 ∧
    x = fun j => MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + γ)) (Λ.exists_monic_division_degree_bound (u j) b)}
  have hlo_136 : Submodule.span ℂ h_loc_10728 = ⊤ := by
    by_contra eva_108
    obtain ⟨f, eq_zero_of_rat_mul_integral, h_loc_9543⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr eva_108) inferInstance
    let cc : Fin m → ℂ := fun i => f (fun j => if i = j then 1 else 0)
    have h_mem_2299 : (∑ j, cc j • u j) ∈ coordinate_subspace J :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu j)
    have h_mem_1292 : (∑ j, cc j • u j) ∈ Stab Λ p := by
      intro b hb
      refine K _ fun z hz h_lt_176 => ?_
      have hx : (fun j => MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + γ)) (Λ.exists_monic_division_degree_bound (u j) b)) ∈ h_loc_10728 :=
        ⟨b, z, hb, hz, h_lt_176, rfl⟩
      have hfx : f (fun j => MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + γ)) (Λ.exists_monic_division_degree_bound (u j) b)) = 0 := by
        have := Submodule.mem_map_of_mem (f := f) (Submodule.subset_span hx)
        rw [h_loc_9543] at this
        exact (Submodule.mem_bot _).mp this
      rw [LinearMap.pi_apply_eq_sum_univ] at hfx
      rw [directional_operator_sum_smul, map_sum]
      rw [← hfx]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    have h_loc_15681 : (∑ j, cc j • u j) = 0 :=
      Submodule.disjoint_def.mp h.disjoint _ h_mem_2299 h_mem_1292
    have hcc : ∀ j, cc j = 0 := Fintype.linearIndependent_iff.mp hli cc h_loc_15681
    apply eq_zero_of_rat_mul_integral
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [show f _ = cc j from rfl, hcc j, smul_zero]
  obtain ⟨B, hBS, h_arg_2178, h_linIndep_55⟩ := exists_linearIndependent ℂ h_loc_10728
  have : Finite B := h_linIndep_55.finite
  haveI : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B ≤ 4 := by
    have h1 : Fintype.card B ≤ m := by
      have := h_linIndep_55.fintype_card_le_finrank
      rw [Module.finrank_fin_fun] at this
      convert this using 1
    have h2 : J.card ≤ 4 := by simpa using Finset.card_le_univ J
    omega
  choose map_polynomial_family_comp adjoint_conjugate_bracket_coordinates h_ne_zero_1195 h_loc_20426 h_lt_176 hxe using fun x : B => hBS x.2
  let hh : B → MvPowerSeries (Fin m) ℂ := fun x => series_of_degree_bound Λ u (adjoint_conjugate_bracket_coordinates x + γ) (map_polynomial_family_comp x)
  have log_height_linear_family : ∀ x, MvPowerSeries.constantCoeff (hh x) = 0 := by
    intro x
    rw [period_series_eq_aeval]
    have := translated_point_vanishes Λ weierstrass_polynomial_specialization_condition p h (adjoint_conjugate_bracket_coordinates x) la hla (h_loc_20426 x).1
      (by rw [hγ]; exact ((h_loc_20426 x).2.2 γ h_arg_6987).1) (map_polynomial_family_comp x) (h_ne_zero_1195 x)
    rwa [hγ] at this
  let H : Ideal (MvPowerSeries (Fin m) ℂ) := Ideal.span (Set.range hh)
  have h2 : power_series_ideal_1 m ≤ H ⊔ power_series_ideal_1 m ^ 2 := by
    intro f hf
    obtain ⟨q, rfl, _⟩ := exists_sum_variables_mul f hf
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ ?_
    have h_loc_24662 : (fun j' => if j = j' then (1 : ℂ) else 0) ∈ Submodule.span ℂ (Set.range (Subtype.val : B → Fin m → ℂ)) := by
      rw [Subtype.range_coe, h_arg_2178, hlo_136]
      trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h_loc_24662
    have hg : (∑ x, a x • hh x) ∈ H :=
      Ideal.sum_mem _ fun x _ => Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨x, rfl⟩)
    have hr : MvPowerSeries.X j - ∑ x, a x • hh x ∈ power_series_ideal_1 m ^ 2 := by
      refine mem_ideal_sq_of_linear_coeff_zero _ ?_ fun k' => ?_
      · show MvPowerSeries.constantCoeff _ = 0
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_sum]
        simp only [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, log_height_linear_family,
          MvPowerSeries.constantCoeff_X, mul_zero, Finset.sum_const_zero, sub_zero]
      · rw [map_sub, map_sum]
        have e1 : ∀ x : B, MvPowerSeries.coeff (Finsupp.single k' 1) (a x • hh x) =
            a x * (x : Fin m → ℂ) k' := by
          intro x
          rw [map_smul, series_derivative_aeval, smul_eq_mul, hxe x]
        rw [Finset.sum_congr rfl fun x _ => e1 x]
        have e2 := congrFun ha k'
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e2
        rw [e2, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial]
        by_cases hjk : j = k'
        · subst hjk; simp
        · rw [if_neg (fun e => hjk (Finsupp.single_left_injective one_ne_zero e).symm), if_neg hjk,
            sub_zero]
    have := Submodule.add_mem_sup hg hr
    rwa [add_sub_cancel] at this
  have hk := ideal_le_sup_pow_of_le_sup_sq H h2 k
  have hgen : Ideal.span (Set.range fun x => hh x ^ c) ≤ translated_series_ideal Λ F n p J Γ p1 u γ := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    have hmem : series_of_degree_bound Λ u (adjoint_conjugate_bracket_coordinates x + γ) (e * map_polynomial_family_comp x ^ c) ∈ translated_series_ideal Λ F n p J Γ p1 u γ :=
      Ideal.subset_span ⟨adjoint_conjugate_bracket_coordinates x, e * map_polynomial_family_comp x ^ c, h_loc_20426 x,
        hep (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self e) (Ideal.pow_mem_pow (h_ne_zero_1195 x) c)),
        rfl⟩
    rw [series_of_degree_bound_mul_pow] at hmem
    have hu' : IsUnit (series_of_degree_bound Λ u (adjoint_conjugate_bracket_coordinates x + γ) e) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, period_series_eq_aeval]
      exact Ne.isUnit (h_lt_176 x)
    exact (Ideal.unit_mul_mem_iff_mem _ hu').mp hmem
  calc power_series_ideal_1 m ^ (4 * c) ≤ (H ⊔ power_series_ideal_1 m ^ k) ^ (4 * c) := Ideal.pow_right_mono hk _
    _ ≤ H ^ (4 * c) ⊔ power_series_ideal_1 m ^ k := sup_pow_add_le H _ (4 * c) (by omega)
    _ ≤ Ideal.span (Set.range fun x => hh x ^ c) ⊔ power_series_ideal_1 m ^ k := by
      refine sup_le_sup_right (span_pow_le_span_powers hh c (4 * c) hc ?_) _
      have : Fintype.card B * (c - 1) ≤ 4 * (c - 1) := Nat.mul_le_mul_right _ hcard
      omega
    _ ≤ translated_series_ideal Λ F n p J Γ p1 u γ ⊔ power_series_ideal_1 m ^ k := sup_le_sup_right hgen _

end residue_matrix_condition_6.WeierstrassPolynomials_1
