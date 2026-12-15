import P.DifferentialExactness_M80580
import P.PolynomialFiltrationMonotone_M19514
import Q.TruncatePowModPrimePower_M43683

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness.polynomial_order_transfer
open MvPolynomial MultivariatePolynomial_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.MultivariateCoefficients

section Universal

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

def shifted_witt_coordinate_polynomial_vector (i : Fin s) : WittVector p (MvPolynomial (polynomial_index_family_2 s m) L) :=
  exi_110 p 1 fun j : Fin m => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

def mv_polynomial_witt_vector_1 : WittVector p (MvPolynomial (polynomial_index_family_2 s m) L) :=
  exi_110 p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))

def witt_auxiliary_polynomial_1 (i₀ : Fin s) (e' : ℕ) (exists_unique_adic_variable_lift : Fin s → ℕ) (v : Fin s × Fin m) :
    MvPolynomial (polynomial_index_family_2 s m) L :=
  if v.1 = i₀ then (mv_polynomial_witt_vector_1 p L * shifted_witt_coordinate_polynomial_vector p L i₀ ^ e').coeff ((v.2 : ℕ) + 1)
  else (shifted_witt_coordinate_polynomial_vector p L v.1 * (shifted_witt_coordinate_polynomial_vector p L i₀ ^ e') ^ (p ^ m - exists_unique_adic_variable_lift v.1)).coeff ((v.2 : ℕ) + 1)

end Universal

section Weights

variable {σ R : Type} [CommRing R]

def weighted_degree_filtration_1 (w : σ → ℕ) : Mri_100 (MvPolynomial σ R) where
  F r := weight_subgroup w (2 * r)
  one := by
    show (1 : MvPolynomial σ R) ∈ weight_subgroup w (2 * 0)
    rw [mul_zero]
    exact (weighted_polynomial_filtration_3 (R := R) w).one
  mul := by
    intro x y a b ha hb
    show a * b ∈ weight_subgroup w (2 * (x + y))
    rw [mul_add]
    exact (weighted_polynomial_filtration_3 (R := R) w).mul ha hb

theorem mem_weighted_polynomial_filtration (w : σ → ℕ) {r : ℤ} {P : MvPolynomial σ R} :
    P ∈ (weighted_degree_filtration_1 (R := R) w).F r ↔ P ∈ weight_subgroup w (2 * r) := Iff.rfl

theorem weighted_polynomial_monotone (w : σ → ℕ) : Monotone (weighted_degree_filtration_1 (R := R) w).F := fun _ _ h =>
  polynomial_filtration_monotone_1 (R := R) w (by omega)

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

theorem witt_coordinate_complexity (i : Fin s) :
    wit_102 (weighted_degree_filtration_1 (R := L) (indexed_monomial_value p (s := s) (m := m))) 0 m (shifted_witt_coordinate_polynomial_vector p L i) := by
  intro j hj
  rw [mem_weighted_polynomial_filtration]
  rcases j with _ | j
  · simp only [shifted_witt_coordinate_polynomial_vector, exi_110, WittVector.coeff_mk, Nat.cast_zero, zero_add, pow_zero, mul_one,
        mul_zero]
    exact (weighted_polynomial_filtration_3 (R := L) _).one
  · simp only [shifted_witt_coordinate_polynomial_vector, exi_110, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine polynomial_filtration_monotone_1 _ ?_ ((weighted_polynomial_filtration_3 _).mul
      (pow_mem_complexity (weighted_polynomial_filtration_3 _) (variable_mem_weight_piece _ (Sum.inr i)) _) (variable_mem_weight_piece _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [indexed_monomial_value, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]

theorem witt_coeff_weighted_filtration_1 : witt_coefficient_condition (weighted_polynomial_filtration_3 (R := L) (indexed_monomial_value p (s := s) (m := m))) 1 m (mv_polynomial_witt_vector_1 p L) := by
  intro j hj
  rcases j with _ | j
  · simp only [mv_polynomial_witt_vector_1, exi_110, WittVector.coeff_mk]
    refine polynomial_filtration_monotone_1 _ (le_of_eq ?_) (variable_mem_weight_piece _ _)
    simp [indexed_monomial_value]
  · simp only [mv_polynomial_witt_vector_1, exi_110, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine polynomial_filtration_monotone_1 _ (le_of_eq ?_) (variable_mem_weight_piece _ _)
    simp [indexed_monomial_value]

theorem lift_mem_weight_subgroup [CharP (MvPolynomial (polynomial_index_family_2 s m) L) p] (i₀ : Fin s) (e' : ℕ) (exists_unique_adic_variable_lift : Fin s → ℕ)
    (v : Fin s × Fin m) :
    witt_auxiliary_polynomial_1 p L i₀ e' exists_unique_adic_variable_lift v ∈ weight_subgroup (indexed_monomial_value p (s := s) (m := m)) ((3 * siegel_family_bound p v : ℕ) : ℤ) := by
  have par_101 := weighted_polynomial_monotone (R := L) (indexed_monomial_value p (s := s) (m := m))
  have hε : wit_102 (weighted_degree_filtration_1 (R := L) (indexed_monomial_value p (s := s) (m := m))) 0 m (shifted_witt_coordinate_polynomial_vector p L i₀ ^ e') :=
    wit_102.pow par_101 (witt_coordinate_complexity p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have wed_100 : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold witt_auxiliary_polynomial_1
  split_ifs with h
  · have h_mem_957 : witt_coefficient_condition (weighted_polynomial_filtration_3 (R := L) (indexed_monomial_value p (s := s) (m := m)))
        ((2 * ((v.2 : ℕ) + 1) : ℕ) : ℤ)
        ((v.2 : ℕ) + 1) (shifted_witt_coordinate_polynomial_vector p L i₀ ^ e') := by
      intro j hj
      have h1 := wit_102.toI par_101 (fun j' hj' => hε j' (hj'.trans hk) :
        wit_102 (weighted_degree_filtration_1 (R := L) (indexed_monomial_value p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1) _) j hj
      rw [mem_weighted_polynomial_filtration] at h1
      refine polynomial_filtration_monotone_1 _ (le_of_eq ?_) h1
      push_cast
      ring
    have hu : witt_coefficient_condition (weighted_polynomial_filtration_3 (R := L) (indexed_monomial_value p (s := s) (m := m))) 1 ((v.2 : ℕ) + 1)
        (mv_polynomial_witt_vector_1 p L) :=
      fun j hj => witt_coeff_weighted_filtration_1 p L j (hj.trans hk)
    refine polynomial_filtration_monotone_1 _ ?_ (witt_coefficient_condition.mul hu h_mem_957 ((v.2 : ℕ) + 1) le_rfl)
    simp only [siegel_family_bound]
    push_cast
    nlinarith [mul_nonneg wed_100 hq]
  · have h1 := wit_102.mul par_101 (witt_coordinate_complexity p L v.1) (wit_102.pow par_101 hε (p ^ m - exists_unique_adic_variable_lift v.1))
        ((v.2 : ℕ) + 1) hk
    rw [mem_weighted_polynomial_filtration] at h1
    refine polynomial_filtration_monotone_1 _ ?_ h1
    simp only [siegel_family_bound]
    push_cast
    nlinarith [mul_nonneg wed_100 hq]

end Weights

section Lemmas

variable (p : ℕ) [Fact p.Prime]

theorem exists_inverse_mod_prime_pow_1 (m : ℕ) (e : ℤ) (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have hp := (Fact.out : p.Prime)
  have projection_intertwines_matrix : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp.pos) m
  have het : (((e % (p : ℤ) ^ m).toNat : ℕ) : ℤ) = e % (p : ℤ) ^ m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ projection_intertwines_matrix.ne')
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rcases m with _ | m
    · simp
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro h
      apply he
      have h1 : (p : ℤ) ∣ e % (p : ℤ) ^ (m + 1) := by rw [← het]; exact_mod_cast h
      have h2 : (p : ℤ) ∣ (p : ℤ) ^ (m + 1) := dvd_pow_self _ (Nat.succ_ne_zero m)
      have h3 : e = e % (p : ℤ) ^ (m + 1) + (p : ℤ) ^ (m + 1) * (e / (p : ℤ) ^ (m + 1)) := by
        rw [Int.emod_def]; ring
      rw [h3]
      exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul]

theorem block_weight_le_siegel_weight {s m : ℕ} (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (block_coordinate_index p i₀) b ≤ Finsupp.weight (siegel_family_bound p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  unfold block_coordinate_index siegel_family_bound
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

theorem weight_triple {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (fun v => 3 * siegel_family_bound p v) b = 3 * Finsupp.weight (siegel_family_bound p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem map_mem_weight_subgroup {σ L R : Type} [CommRing L] [CommRing R] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ weight_subgroup w x) : map g P ∈ weight_subgroup w x :=
  (mem_weight_subgroup_iff_1 w).2 fun b hb => (mem_weight_subgroup_iff_1 w).1 h b (support_map_subset g P hb)

theorem witt_coefficient_eq_of_truncation_eq {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  have := congrArg (fun c => TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1)) c) h
  simpa [WittVector.coeff_truncate] using this

theorem witt_truncation_congr {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) (w : WittVector p A)
    (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (exi_110 p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun k => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with ⟨_ | k, hk⟩
  · simp [exi_110, h0]
  · simp only [exi_110, WittVector.coeff_mk]
    rw [dif_pos (show k < m by omega), hy]

end Lemmas

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness.polynomial_order_transfer

open MvPolynomial MultivariatePolynomial_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.MultivariateCoefficients w_arith.exists_symplectic_action_with_shift.DifferentialExactness.polynomial_order_transfer in
theorem w_arith.exists_symplectic_action_with_shift.DifferentialExactness.shifted_differential_exactness : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    w_arith.exists_symplectic_action_with_shift.DifferentialExactness.weighted_polynomial_condition_13 p K := by
  intro p _ K _ _
  unfold w_arith.exists_symplectic_action_with_shift.DifferentialExactness.weighted_polynomial_condition_13 w_arith.exists_symplectic_action_with_shift.DifferentialExactness.polynomial_order_transfer w_arith.exists_symplectic_action_with_shift.DifferentialExactness.graded_vanishing_condition
  intro h_loc_86 h_loc_18302 R _ _ s m W V q hqV hqW e i₀ N he h_loc_10654
  obtain ⟨hc1, nor_101, hc3⟩ := w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.variable_substitution p K s m R e i₀ q
  have h_loc_2066 : weighted_polynomial_relation_1 (siegel_family_bound p) W (graded_coordinate_endomorphism p R m e i₀ q) := hc1 W hqW
  have h_loc_19647 : weighted_polynomial_relation_1 (block_coordinate_index p i₀) (min N W) (graded_coordinate_endomorphism p R m e i₀ q) := fun b hb =>
    le_min (h_loc_10654 b hb) ((block_weight_le_siegel_weight p i₀ b).trans (h_loc_2066 b hb))
  obtain ⟨exists_unique_adic_variable_lift, het⟩ : ∃ exists_unique_adic_variable_lift : Fin s → ℕ, ∀ i, exists_unique_adic_variable_lift i = (e i % (p : ℤ) ^ m).toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := exists_inverse_mod_prime_pow_1 p m (e i₀) he
  rw [← het] at lie_bracket_eq_zero_of_ne
  haveI : CharP (MvPolynomial (polynomial_index_family_2 s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  obtain ⟨G, hG⟩ : ∃ G : Fin s × Fin m → MvPolynomial (polynomial_index_family_2 s m) R,
      ∀ v, G v = map (algebraMap K R) (witt_auxiliary_polynomial_1 p K i₀ e' exists_unique_adic_variable_lift v) := ⟨_, fun _ => rfl⟩
  refine ⟨∑ b ∈ (graded_coordinate_endomorphism p R m e i₀ q).support, C ((graded_coordinate_endomorphism p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : polynomial_index_family_2 s m) ^ (min N W - Finsupp.weight (block_coordinate_index p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, ?_, ?_, ?_⟩
  · intro a
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have h_loc_5629 : C ((graded_coordinate_endomorphism p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : polynomial_index_family_2 s m) ^ (min N W - Finsupp.weight (block_coordinate_index p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((graded_coordinate_endomorphism p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0) : polynomial_index_family_2 s m) ^ (min N W - Finsupp.weight (block_coordinate_index p i₀) b) *
            ∏ v ∈ b.support, witt_auxiliary_polynomial_1 p K i₀ e' exists_unique_adic_variable_lift v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [h_loc_5629, coeff_C_mul, coeff_map, mul_comm ((graded_coordinate_endomorphism p R m e i₀ q).coeff b), ← Algebra.smul_def]
    exact V.smul_mem _ (nor_101 V hqV b)
  · rw [← mem_weight_subgroup_iff]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have h_measurable_43 : ∀ v, G v ∈ weight_subgroup (indexed_monomial_value p (s := s) (m := m)) ((3 * siegel_family_bound p v : ℕ) : ℤ) :=
        fun v => by
      rw [hG]
      exact map_mem_weight_subgroup (algebraMap K R) _ (lift_mem_weight_subgroup p K i₀ e' exists_unique_adic_variable_lift v)
    have height_bound_prod := monomial_substitution_mem_weight (fun v => 3 * siegel_family_bound p v) (indexed_monomial_value p (s := s) (m := m)) G h_measurable_43 b
    have hX := pow_mem_complexity (weighted_polynomial_filtration_3 (R := R) (indexed_monomial_value p (s := s) (m := m)))
      (variable_mem_weight_piece (R := R) (indexed_monomial_value p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (block_coordinate_index p i₀) b)
    have h := (weighted_polynomial_filtration_3 (R := R) _).mul ((weighted_polynomial_filtration_3 (R := R) _).mul
      (constant_mem_weight_subgroup (indexed_monomial_value p (s := s) (m := m)) ((graded_coordinate_endomorphism p R m e i₀ q).coeff b)) hX) height_bound_prod
    refine polynomial_filtration_monotone_1 _ ?_ h
    have h2 := h_loc_2066 b hb
    have h3 : min N W - Finsupp.weight (block_coordinate_index p i₀) b ≤ W := (Nat.sub_le _ _).trans (min_le_right _ _)
    have h4 : indexed_monomial_value p (s := s) (m := m) (Sum.inl (none, 0)) = 1 := by simp [indexed_monomial_value]
    rw [weight_triple p b, h4]
    push_cast
    omega
  · intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have mem_base_of_mem_dvr_localizations : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have projection_intertwines_matrix : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, exists_unique_adic_variable_lift i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) projection_intertwines_matrix
      have h2 := Int.emod_nonneg (e i) projection_intertwines_matrix.ne'
      have h3 : ((exists_unique_adic_variable_lift i : ℕ) : ℤ) < ((p ^ m : ℕ) : ℤ) := by
        rw [het i, Int.toNat_of_nonneg h2]
        push_cast
        exact h1
      exact_mod_cast h3
    obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (polynomial_index_family_2 s m) K →+* A,
        φ = eval₂Hom (f.toRingHom.comp (algebraMap K R)) (witt_coordinate_assignment p u u' t) := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : Fin s → WittVector p A,
        ∀ i, n i = WittVector.teichmuller p (t i) * u' i := ⟨_, fun _ => rfl⟩
    have form_nonneg_of_mem : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, teichmuller_mul_coeff_2, pow_zero, pow_one, mem_base_of_mem_dvr_localizations]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [PolynomialIdentities_6.witt_pow_coeff_zero, form_nonneg_of_mem, one_pow]
    have h_loc_10578 : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [teichmuller_mul_coeff_2, pow_zero, pow_one, mul_comm, ha]
    have h_loc_8439 : witt_coordinate_assignment p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [witt_coordinate_assignment]
    have h_loc_23 : WittVector.truncate (m + 1) (WittVector.map φ (mv_polynomial_witt_vector_1 p K (s := s) (m := m))) =
        WittVector.truncate (m + 1) u := by
      simp only [mv_polynomial_witt_vector_1, map_witt_head_tail]
      refine witt_truncation_congr p _ _ u ?_ fun j => ?_
      · rw [hφ]; simp [witt_coordinate_assignment]
      · rw [hφ]; simp [witt_coordinate_assignment]
    have h_loc_13634 : ∀ i, WittVector.truncate (m + 1) (WittVector.map φ (shifted_witt_coordinate_polynomial_vector p K (m := m) i)) =
        WittVector.truncate (m + 1) (n i) := fun i => by
      simp only [shifted_witt_coordinate_polynomial_vector, map_witt_head_tail]
      refine witt_truncation_congr p _ _ (n i) ?_ fun j => ?_
      · rw [form_nonneg_of_mem, map_one]
      · rw [hn, teichmuller_mul_coeff_2, hφ]; simp [witt_coordinate_assignment]
    have h_loc_12063 : ∀ v : Fin s × Fin m, φ (witt_auxiliary_polynomial_1 p K i₀ e' exists_unique_adic_variable_lift v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff ((v.2 : ℕ) + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - exists_unique_adic_variable_lift v.1)).coeff ((v.2 : ℕ) + 1) := fun v => by
      have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
      unfold witt_auxiliary_polynomial_1
      split_ifs with h
      · rw [← WittVector.map_coeff]
        refine witt_coefficient_eq_of_truncation_eq p ?_ hk
        simp only [map_mul, map_pow, h_loc_23, h_loc_13634]
      · rw [← WittVector.map_coeff]
        refine witt_coefficient_eq_of_truncation_eq p ?_ hk
        simp only [map_mul, map_pow, h_loc_13634]
    obtain ⟨y, hy⟩ : ∃ y : Fin s × Fin m → A, ∀ v, y v =
        if v.1 = i₀ then a ^ p ^ ((v.2 : ℕ) + 1) * φ (witt_auxiliary_polynomial_1 p K i₀ e' exists_unique_adic_variable_lift v)
        else φ (witt_auxiliary_polynomial_1 p K i₀ e' exists_unique_adic_variable_lift v) := ⟨_, fun _ => rfl⟩
    have h_loc_10308 : ∀ v, eval₂ f.toRingHom (witt_coordinate_assignment p u u' t) (G v) = φ (witt_auxiliary_polynomial_1 p K i₀ e' exists_unique_adic_variable_lift v) :=
        fun v => by
      rw [hG, hφ, eval₂_map, coe_eval₂Hom]
    have h_loc_7876 : ∀ v, witt_coordinate_assignment p (m := m) u u' t (Sum.inl (none, 0)) ^ block_coordinate_index p i₀ v * y v =
        eval₂ f.toRingHom (witt_coordinate_assignment p u u' t) (G v) := fun v => by
      rw [h_loc_10308, h_loc_8439, hy]
      by_cases h : v.1 = i₀
      · rw [if_pos h, block_coordinate_index, if_pos h, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
      · rw [if_neg h, block_coordinate_index, if_neg h, pow_zero, one_mul]
    have hH := h_loc_18302 R A (Fin s × Fin m) (polynomial_index_family_2 s m) f.toRingHom (block_coordinate_index p i₀) (min N W)
      (graded_coordinate_endomorphism p R m e i₀ q) y G (witt_coordinate_assignment p u u' t) (Sum.inl (none, 0)) h_loc_19647 h_loc_7876
    rw [h_loc_8439] at hH
    rw [← hH, hc3 A f.toRingHom y]
    refine congrArg (fun c => u.coeff 0 ^ min N W * c)
        (congrArg (fun g => eval₂ f.toRingHom g q) (funext fun v => ?_))
    obtain ⟨i, j⟩ := v
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (exi_110 p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine witt_truncation_congr p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, h_loc_10578, hε0, one_mul]
      · show y (i₀, j') = _
        rw [hy, if_pos rfl, h_loc_12063, if_pos rfl, mul_assoc, teichmuller_mul_coeff_2]
    have h_ne_5 : ∀ i', i' ≠ i₀ → WittVector.truncate (m + 1) (exi_110 p 1 fun j' => y (i', j')) =
        WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - exists_unique_adic_variable_lift i')) := fun i' hi' => by
      refine witt_truncation_congr p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, form_nonneg_of_mem, PolynomialIdentities_6.witt_pow_coeff_zero, hε0, one_pow, one_mul]
      · show y (i', j') = _
        rw [hy, if_neg hi', h_loc_12063, if_neg hi']
    rw [← het i]
    have hT : WittVector.truncate (m + 1) ((exi_110 p 1 fun j' => y (i₀, j')) ^ exists_unique_adic_variable_lift i *
          (if i = i₀ then 1 else exi_110 p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ exists_unique_adic_variable_lift i * n i) := by
      by_cases hi : i = i₀
      · rw [if_pos hi, hi, mul_one]
        calc WittVector.truncate (m + 1) ((exi_110 p 1 fun j' => y (i₀, j')) ^ exists_unique_adic_variable_lift i₀)
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ exists_unique_adic_variable_lift i₀) *
                WittVector.truncate (m + 1) (n i₀ ^ (e' * exists_unique_adic_variable_lift i₀)) := by
              rw [map_pow, hV0, ← map_pow, mul_pow (WittVector.teichmuller p a * u), ← pow_mul,
                  map_mul]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ exists_unique_adic_variable_lift i₀) *
                WittVector.truncate (m + 1) (n i₀) := by
              rw [PolynomialIdentities_6.truncate_pow_mod_prime_power (form_nonneg_of_mem i₀) (e' * exists_unique_adic_variable_lift i₀), lie_bracket_eq_zero_of_ne,
                  ← PolynomialIdentities_6.truncate_pow_mod_prime_power (form_nonneg_of_mem i₀) 1,
                pow_one]
          _ = _ := (map_mul _ _ _).symm
      · rw [if_neg hi]
        have hP : p ^ m = exists_unique_adic_variable_lift i + (p ^ m - exists_unique_adic_variable_lift i) := (Nat.add_sub_cancel' (hlt i).le).symm
        calc WittVector.truncate (m + 1)
              ((exi_110 p 1 fun j' => y (i₀, j')) ^ exists_unique_adic_variable_lift i * exi_110 p 1 fun j' => y (i, j'))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ exists_unique_adic_variable_lift i *
                (n i * (n i₀ ^ e') ^ (p ^ m - exists_unique_adic_variable_lift i))) := by
              simp only [map_mul, map_pow, hV0, h_ne_5 i hi]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ exists_unique_adic_variable_lift i * n i *
                (n i₀ ^ e') ^ (exists_unique_adic_variable_lift i + (p ^ m - exists_unique_adic_variable_lift i))) := by
              congr 1
              ring
          _ = _ := by
              rw [← hP, map_mul (WittVector.truncate (m + 1))
                  ((WittVector.teichmuller p a * u) ^ exists_unique_adic_variable_lift i * n i),
                truncate_prime_power_eq_one hε0, mul_one]
    have hN := h_loc_86 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    rw [← het i] at hN
    have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [teichmuller_mul_coeff_2, WittVector.mul_coeff_zero, teichmuller_mul_coeff_2, PolynomialIdentities_6.witt_pow_coeff_zero,
          h_loc_10578] at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      rw [← h0, mul_comm, hx i]
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * mem_base_of_mem_dvr_localizations i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by
          rw [teichmuller_mul_coeff_2, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ exists_unique_adic_variable_lift i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN ((j : ℕ) + 1) hk, hct, ← hn]
      _ = _ := (witt_coefficient_eq_of_truncation_eq p hT hk).symm
