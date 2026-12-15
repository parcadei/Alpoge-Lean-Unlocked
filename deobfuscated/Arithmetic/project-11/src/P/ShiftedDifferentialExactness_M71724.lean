import P.PairedGeneratorFrames_M93603
import Q.TruncatePowModPrimePower_M43683
import P.MapWittHeadTail_M22150

noncomputable section

namespace ExplicitBounds_1.IntegralPolynomialModel

open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2

section Helpers

variable {p : ℕ} [Fact p.Prime]

private theorem map_witt_of_head_tail {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ}
    (x₀ : A) (y : Fin m → A) :
    WittVector.map g (witt_of_head_tail p x₀ y) = witt_of_head_tail p (g x₀) (fun j => g (y j)) := by
  ext (_ | j)
  · simp [witt_of_head_tail]
  · simp only [WittVector.map_coeff, witt_of_head_tail, WittVector.coeff_mk]
    split_ifs <;> simp

private theorem coeff_eq_of_truncate_eq_1 {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1))) h

private theorem truncate_witt_of_head_tail {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A)
    (w : WittVector p A) (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff (j + 1)) :
    WittVector.truncate (m + 1) (witt_of_head_tail p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun ⟨k, hk⟩ => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with _ | k
  · simp [witt_of_head_tail, h0]
  · simp [witt_of_head_tail, show k < m by omega, hy]

variable (p)

private theorem exists_inverse_mod_prime_pow (m : ℕ) {e : ℤ} (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have projection_intertwines_matrix : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (Int.emod_nonneg _ projection_intertwines_matrix.ne'),
      Int.isCoprime_iff_gcd_eq_one, Nat.cast_pow, Int.gcd_emod, ← Int.isCoprime_iff_gcd_eq_one]
    exact ((Nat.prime_iff_prime_int.mp Fact.out).coprime_iff_not_dvd.2 he).pow_left.symm
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ZMod.natCast_zmod_val,
    ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul, Nat.cast_one]

variable (L : Type) [CommRing L] {s m : ℕ}

private def universal_witt_vector_1 (i : Fin s) : WittVector p (MvPolynomial (polynomial_index_type_4 s m) L) :=
  witt_of_head_tail p 1 fun j : Fin m =>
    X (Sum.inr i) ^ p ^ (j + 1 : ℕ) * X (Sum.inl (some i, j.succ))

private def universal_witt_polynomial_1 : WittVector p (MvPolynomial (polynomial_index_type_4 s m) L) :=
  witt_of_head_tail p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))

private def differential_expression (i₀ : Fin s) (e' : ℕ) (exists_unique_adic_variable_lift : Fin s → ℕ) (v : Fin s × Fin m) :
    MvPolynomial (polynomial_index_type_4 s m) L :=
  if v.1 = i₀ then (universal_witt_polynomial_1 p L * universal_witt_vector_1 p L i₀ ^ e').coeff (v.2 + 1)
  else
    (universal_witt_vector_1 p L v.1 * (universal_witt_vector_1 p L i₀ ^ e') ^ (p ^ m - exists_unique_adic_variable_lift v.1)).coeff (v.2 + 1)

end Helpers

section Weights


variable {σ R : Type} [CommRing R]

private def weighted_degree_filtration_2 (w : σ → ℕ) : Mri_100 (MvPolynomial σ R) where
  F r := weighted_polynomial_atlas_submodule w (2 * r)
  one := by
    rw [mul_zero]
    exact (polynomial_complexity_filtration (R := R) w).one
  mul {x y _ _} ha hb := by
    change _ ∈ weighted_polynomial_atlas_submodule w (2 * (x + y))
    rw [mul_add]
    exact (polynomial_complexity_filtration (R := R) w).mul ha hb

private theorem weighted_polynomial_space_monotone (w : σ → ℕ) :
    Monotone (weighted_degree_filtration_2 (R := R) w).F := fun _ _ h =>
  monotone_polynomial_complexity_filtration (R := R) w (by omega)

private theorem map_mem_weight_subgroup {L : Type} [CommRing L] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ weighted_polynomial_atlas_submodule w x) : map g P ∈ weighted_polynomial_atlas_submodule w x :=
  (mem_weighted_submodule_iff w).2 fun b hb => (mem_weighted_submodule_iff w).1 h b (support_map_subset g P hb)

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

omit [Fact p.Prime] in
private theorem witt_coordinate_complexity_le (i : Fin s) :
    wit_102 (weighted_degree_filtration_2 (R := L) (indexed_monomial_value p (s := s) (m := m))) 0 m
      (universal_witt_vector_1 p L i) := by
  rintro (_ | j) hj
  · simp only [universal_witt_vector_1, witt_of_head_tail, WittVector.coeff_mk]
    exact (polynomial_complexity_filtration (R := L) _).one
  · simp only [universal_witt_vector_1, witt_of_head_tail, WittVector.coeff_mk, show j < m by omega,
      dite_true]
    refine monotone_polynomial_complexity_filtration _ ?_ ((polynomial_complexity_filtration _).mul
      (ExplicitBounds_1.pow_mem_complexity (polynomial_complexity_filtration _) (variable_mem_weighted_submodule _ (Sum.inr i)) _) (variable_mem_weighted_submodule _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [indexed_monomial_value, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]

omit [Fact p.Prime] in
private theorem complexity_filtration_witt_condition :
    witt_coefficient_condition (polynomial_complexity_filtration (R := L) (indexed_monomial_value p (s := s) (m := m))) 1 m (universal_witt_polynomial_1 p L) := by
  rintro (_ | j) hj <;>
  · simp only [universal_witt_polynomial_1, witt_of_head_tail, WittVector.coeff_mk]
    try simp only [show j < m by omega, dite_true]
    exact monotone_polynomial_complexity_filtration _ (le_of_eq (by simp [indexed_monomial_value])) (variable_mem_weighted_submodule _ _)

private theorem variable_lift_mem_weighted_submodule [CharP (MvPolynomial (polynomial_index_type_4 s m) L) p] (i₀ : Fin s) (e' : ℕ)
    (exists_unique_adic_variable_lift : Fin s → ℕ) (v : Fin s × Fin m) :
    differential_expression p L i₀ e' exists_unique_adic_variable_lift v ∈
      weighted_polynomial_atlas_submodule (indexed_monomial_value p (s := s) (m := m)) (3 * prime_local_pole_data p v : ℕ) := by
  have hmono := weighted_polynomial_space_monotone (R := L) (indexed_monomial_value p (s := s) (m := m))
  have hε := wit_102.pow hmono (witt_coordinate_complexity_le p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have wed_100 : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold differential_expression
  split_ifs
  · have h_mem_957 : witt_coefficient_condition (polynomial_complexity_filtration (R := L) (indexed_monomial_value p (s := s) (m := m))) (2 * ((v.2 : ℕ) + 1))
        ((v.2 : ℕ) + 1) (universal_witt_vector_1 p L i₀ ^ e') := fun j hj => by
      have h1 := wit_102.toI hmono (fun j' hj' => hε j' (hj'.trans hk) :
        wit_102 (weighted_degree_filtration_2 (R := L) (indexed_monomial_value p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1)
          _) j hj
      exact monotone_polynomial_complexity_filtration _ (le_of_eq (by push_cast; ring)) h1
    refine monotone_polynomial_complexity_filtration _ ?_ (witt_coefficient_condition.mul
        (fun j hj => complexity_filtration_witt_condition p L j (hj.trans hk)) h_mem_957
      ((v.2 : ℕ) + 1) le_rfl)
    simp only [prime_local_pole_data]
    push_cast
    nlinarith [mul_nonneg wed_100 hq]
  · have h1 := wit_102.mul hmono (witt_coordinate_complexity_le p L v.1)
      (wit_102.pow hmono hε (p ^ m - exists_unique_adic_variable_lift v.1)) ((v.2 : ℕ) + 1) hk
    refine monotone_polynomial_complexity_filtration _ ?_ h1
    simp only [prime_local_pole_data]
    push_cast
    nlinarith [mul_nonneg wed_100 hq]

end Weights

theorem shifted_differential_exactness : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    weighted_polynomial_condition_13 p K := by
  intro p _ K _ _ h_loc_86 h_loc_18302 R _ _ s m W V q hqV hqW e i₀ N he h_loc_10654
  have h_loc_84 := multivariate_polynomial_hypothesis_3.weighted_relation_of_local_pole_data p K s m R e i₀ q
  have h_loc_2066 : weighted_polynomial_relation_1 (prime_local_pole_data p) W (variable_substitution p R m e i₀ q) := h_loc_84.1 W hqW
  have h_mem_414 : ∀ b, (variable_substitution p R m e i₀ q).coeff b ∈ V := h_loc_84.2.1 V hqV
  have h_loc_19647 : weighted_polynomial_relation_1 (relation_coefficient p i₀) (min N W) (variable_substitution p R m e i₀ q) := fun b hb => by
    refine le_min (h_loc_10654 b hb) (le_trans ?_ (h_loc_2066 b hb))
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
    unfold relation_coefficient prime_local_pole_data
    split_ifs
    exacts [Nat.le_mul_of_pos_left _ (Nat.succ_pos _), Nat.zero_le _]
  set exists_unique_adic_variable_lift : Fin s → ℕ := fun i => (e i % (p : ℤ) ^ m).toNat with het
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := exists_inverse_mod_prime_pow p m he
  have : CharP (MvPolynomial (polynomial_index_type_4 s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  set G : Fin s × Fin m → MvPolynomial (polynomial_index_type_4 s m) R :=
    fun v => map (algebraMap K R) (differential_expression p K i₀ e' exists_unique_adic_variable_lift v) with hG
  refine ⟨∑ b ∈ (variable_substitution p R m e i₀ q).support, C ((variable_substitution p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : polynomial_index_type_4 s m) ^ (min N W - Finsupp.weight (relation_coefficient p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, fun a => ?_, ?_, ?_⟩
  ·
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have h_loc_5629 : C ((variable_substitution p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : polynomial_index_type_4 s m) ^ (min N W - Finsupp.weight (relation_coefficient p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((variable_substitution p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0)) ^ (min N W - Finsupp.weight (relation_coefficient p i₀) b) *
            ∏ v ∈ b.support, differential_expression p K i₀ e' exists_unique_adic_variable_lift v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [h_loc_5629, coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
    exact V.smul_mem _ (h_mem_414 b)
  ·
    rw [← mem_weighted_submodule_iff_1]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have height_bound_prod := prod_pow_mem_weighted_submodule (fun v => 3 * prime_local_pole_data p v) (indexed_monomial_value p) G
      (fun v => map_mem_weight_subgroup _ _ (variable_lift_mem_weighted_submodule p K i₀ e' exists_unique_adic_variable_lift v)) b
    have hX := ExplicitBounds_1.pow_mem_complexity (polynomial_complexity_filtration (R := R) (indexed_monomial_value p))
      (variable_mem_weighted_submodule (R := R) (indexed_monomial_value p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (relation_coefficient p i₀) b)
    refine monotone_polynomial_complexity_filtration _ ?_ ((polynomial_complexity_filtration _).mul ((polynomial_complexity_filtration _).mul
      (constant_mem_weighted_submodule _ ((variable_substitution p R m e i₀ q).coeff b)) hX) height_bound_prod)
    have h2 := h_loc_2066 b hb
    have h3 : min N W - Finsupp.weight (relation_coefficient p i₀) b ≤ W :=
      (Nat.sub_le _ _).trans (min_le_right _ _)
    have hw : Finsupp.weight (fun v => 3 * prime_local_pole_data p v) b =
        3 * Finsupp.weight (prime_local_pole_data p) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hw, show indexed_monomial_value p (Sum.inl (none, 0) : polynomial_index_type_4 s m) = 1 by simp [indexed_monomial_value]]
    push_cast
    omega
  ·
    intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have mem_base_of_mem_dvr_localizations : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have projection_intertwines_matrix : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, exists_unique_adic_variable_lift i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) projection_intertwines_matrix
      have h2 := Int.emod_nonneg (e i) projection_intertwines_matrix.ne'
      zify [h2]
      simpa [het, Int.toNat_of_nonneg h2] using h1
    set φ : MvPolynomial (polynomial_index_type_4 s m) K →+* A :=
      eval₂Hom (f.toRingHom.comp (algebraMap K R)) (logValue_1 p u u' t) with hφ
    set n : Fin s → WittVector p A := fun i => WittVector.teichmuller p (t i) * u' i with hn
    have form_nonneg_of_mem : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, teichmuller_mul_coeff_2, pow_zero, pow_one, mem_base_of_mem_dvr_localizations]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [PolynomialIdentities_6.witt_pow_coeff_zero, form_nonneg_of_mem, one_pow]
    have h_loc_10578 : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [teichmuller_mul_coeff_2, pow_zero, pow_one, mul_comm, ha]
    have h_loc_8439 : logValue_1 p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [logValue_1]
    have h_loc_23 : WittVector.truncate (m + 1) (WittVector.map φ (universal_witt_polynomial_1 p K)) =
        WittVector.truncate (m + 1) u := by
      simp only [universal_witt_polynomial_1, map_witt_of_head_tail]
      exact truncate_witt_of_head_tail _ _ u (by simp [hφ, logValue_1]) fun j => by
        simp [hφ, logValue_1]
    have h_loc_13634 : ∀ i, WittVector.truncate (m + 1)
        (WittVector.map φ (universal_witt_vector_1 p K i)) = WittVector.truncate (m + 1) (n i) :=
      fun i => by
      simp only [universal_witt_vector_1, map_witt_of_head_tail]
      refine truncate_witt_of_head_tail _ _ (n i) (by rw [form_nonneg_of_mem, map_one]) fun j => ?_
      rw [hn, teichmuller_mul_coeff_2]
      simp [hφ, logValue_1]
    have h_loc_12063 : ∀ v : Fin s × Fin m, φ (differential_expression p K i₀ e' exists_unique_adic_variable_lift v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff (v.2 + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - exists_unique_adic_variable_lift v.1)).coeff (v.2 + 1) := fun v => by
      unfold differential_expression
      split_ifs <;>
      · rw [← WittVector.map_coeff]
        refine coeff_eq_of_truncate_eq_1 ?_ v.2.isLt
        simp only [map_mul, map_pow, h_loc_23, h_loc_13634]
    set y : Fin s × Fin m → A := fun v =>
      if v.1 = i₀ then a ^ p ^ (v.2 + 1 : ℕ) * φ (differential_expression p K i₀ e' exists_unique_adic_variable_lift v)
      else φ (differential_expression p K i₀ e' exists_unique_adic_variable_lift v) with hy
    have h_loc_7876 : ∀ v, logValue_1 p (m := m) u u' t (Sum.inl (none, 0)) ^ relation_coefficient p i₀ v * y v =
        eval₂ f.toRingHom (logValue_1 p u u' t) (G v) := fun v => by
      simp only [hG, hy, h_loc_8439, eval₂_map]
      by_cases h : v.1 = i₀
      · simp only [h, ↓reduceIte, relation_coefficient, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
        rfl
      · simp only [h, ↓reduceIte, relation_coefficient, pow_zero, one_mul]
        rfl
    have hH := h_loc_18302 R A (Fin s × Fin m) (polynomial_index_type_4 s m) f.toRingHom (relation_coefficient p i₀) (min N W)
      (variable_substitution p R m e i₀ q) y G (logValue_1 p u u' t) (Sum.inl (none, 0)) h_loc_19647 h_loc_7876
    rw [h_loc_8439] at hH
    have h_loc_12592 : eval₂ f.toRingHom y (variable_substitution p R m e i₀ q) = _ :=
      h_loc_84.2.2 A f.toRingHom y
    rw [← hH, h_loc_12592]
    congr 2
    funext ⟨i, j⟩
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (witt_of_head_tail p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine truncate_witt_of_head_tail _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, h_loc_10578, hε0, one_mul]
      · simp only [hy, h_loc_12063, ↓reduceIte, mul_assoc, teichmuller_mul_coeff_2]
    have h_ne_5 : ∀ i' ≠ i₀,
        WittVector.truncate (m + 1) (witt_of_head_tail p 1 fun j' => y (i', j')) =
          WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - exists_unique_adic_variable_lift i')) := fun i' hi' => by
      refine truncate_witt_of_head_tail _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, form_nonneg_of_mem, PolynomialIdentities_6.witt_pow_coeff_zero, hε0, one_pow, one_mul]
      · simp only [hy, h_loc_12063, hi', ↓reduceIte]
    have hT : WittVector.truncate (m + 1) ((witt_of_head_tail p 1 fun j' => y (i₀, j')) ^ exists_unique_adic_variable_lift i *
          (if i = i₀ then 1 else witt_of_head_tail p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ exists_unique_adic_variable_lift i * n i) := by
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, mul_one]
        rw [map_pow, hV0, ← map_pow, mul_pow, ← pow_mul, map_mul,
          map_mul, PolynomialIdentities_6.truncate_pow_mod_prime_power (form_nonneg_of_mem i) (e' * exists_unique_adic_variable_lift i), lie_bracket_eq_zero_of_ne,
          ← PolynomialIdentities_6.truncate_pow_mod_prime_power (form_nonneg_of_mem i) 1, pow_one]
      · simp only [hi, ↓reduceIte]
        rw [map_mul, map_pow, hV0, h_ne_5 i hi, ← map_pow, ← map_mul]
        calc WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ exists_unique_adic_variable_lift i *
              (n i * (n i₀ ^ e') ^ (p ^ m - exists_unique_adic_variable_lift i)))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ exists_unique_adic_variable_lift i * n i *
                (n i₀ ^ e') ^ p ^ m) := by
              conv_rhs => rw [← Nat.add_sub_cancel' (hlt i).le, pow_add]
              ring
          _ = _ := by rw [map_mul _ (_ * n i), truncate_prime_power_eq_one hε0, mul_one]
    have hN := h_loc_86 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [teichmuller_mul_coeff_2, WittVector.mul_coeff_zero, teichmuller_mul_coeff_2, PolynomialIdentities_6.witt_pow_coeff_zero, h_loc_10578]
        at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
        rw [← h0, mul_comm, hx i]
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * mem_base_of_mem_dvr_localizations i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by
          rw [teichmuller_mul_coeff_2, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ exists_unique_adic_variable_lift i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN _ hk, hct]
      _ = _ := (coeff_eq_of_truncate_eq_1 hT hk).symm

end ExplicitBounds_1.IntegralPolynomialModel
