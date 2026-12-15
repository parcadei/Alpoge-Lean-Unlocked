module
public import P.PairCostLeOfMinimal_M14627

@[expose] public section

noncomputable section

namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

namespace polynomial_degree_condition_3

open MvPolynomial MultivariatePolynomial_2

section h_arg_5897

def recursive_sequence {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then recursive_sequence step k else 0) j
termination_by j

theorem recursive_sequence_eq_step {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (exists_square_parameter_configuration : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    recursive_sequence step j = step (recursive_sequence step) j := by
  rw [recursive_sequence]
  exact exists_square_parameter_configuration _ _ _ fun k hk => by simp [hk]

end h_arg_5897

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem pow_mem_growth_filtration (Φ : PolynomialGrowthFiltration K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) :
    x ^ n ∈ Φ.F (n * a) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact Φ.mul ih hx

theorem eval_mem_growth_filtration (Φ : PolynomialGrowthFiltration K R s H) {Λ σ : Type} [CommRing Λ] (c : Λ →+* R)
    (hc : ∀ r, c r ∈ Φ.F 0) (x : σ → R) (hx : ∀ v, x v ∈ Φ.F 1) {Q : MvPolynomial σ Λ} {d : ℕ}
    (hQ : Q.totalDegree ≤ d) : eval₂ c x Q ∈ Φ.F d := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun b hb => ?_
  have height_bound_prod : ∀ t : Finset σ, ∏ v ∈ t, x v ^ b v ∈ Φ.F (∑ v ∈ t, b v) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert v t wed_100 ih =>
      rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
      simpa using Φ.mul (pow_mem_growth_filtration Φ (hx v) (b v)) ih
  have hle : ∑ v ∈ b.support, b v ≤ d := (le_totalDegree hb).trans hQ
  exact Φ.mono hle (by simpa using Φ.mul (hc (Q.coeff b)) (height_bound_prod b.support))

theorem total_degree_pderiv_le_of_le_succ {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem witt_eval_constant_coeff_1 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {R : Type} [CommRing R]
    [Algebra K R] {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
    (b : σ → WittVector p A) (x : σ → R) (hb : ∀ v, (b v).coeff 0 = f (x v))
    (Q : MvPolynomial σ (WittVector p K)) : (witt_polynomial_eval p K b Q).coeff 0 = f (aeval_ad_mul_vec_eq_zero_descends p K x Q) := by
  change WittVector.constantCoeff (eval₂ (algebraic_relation_of_cofinite_specializations p K A) b Q) = f.toRingHom (eval₂ _ x Q)
  rw [eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext r
    show (WittVector.map (algebraMap K A) r).coeff 0 = f (algebraMap K R (r.coeff 0))
    rw [WittVector.map_coeff, AlgHom.commutes]
  · funext v
    exact hb v

theorem truncated_witt_coeff {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

section Witt

variable (p : ℕ) {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]

variable {s : ℕ}

def witt_coordinate_family (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → GradedVanishingFiltration R s m) (o : Option (Fin s)) :
    WittVector p (GradedVanishingFiltration R s m) :=
  o.elim (exi_110 p (C y) fun k : Fin m => e k) fun i => exi_110 p (C (ξ i)) fun k => X (i, k)

theorem witt_coordinate_constant_coeff (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → GradedVanishingFiltration R s m) (o : Option (Fin s)) :
    (witt_coordinate_family p y ξ m e o).coeff 0 = C (o.elim y ξ) := by
  rcases o with _ | i <;> rfl

theorem witt_coordinate_none_succ_coeff (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → GradedVanishingFiltration R s m) {n : ℕ}
    (hn : n < m) : (witt_coordinate_family p y ξ m e none).coeff (n + 1) = e n := by
  show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) = e n
  simp [hn]

theorem witt_coordinate_coeff_succ (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → GradedVanishingFiltration R s m) (i : Fin s)
    {n : ℕ} (hn : n < m) : (witt_coordinate_family p y ξ m e (some i)).coeff (n + 1) = X (i, ⟨n, hn⟩) := by
  show (if h : n < m then (X (i, ⟨n, h⟩) : GradedVanishingFiltration R s m) else 0) = _
  simp [hn]

theorem witt_coordinate_comparison (y : R) (ξ : Fin s → R) {m : ℕ} {e e' : ℕ → GradedVanishingFiltration R s m} {j : ℕ}
    (h : ∀ k < j, e k = e' k) (o : Option (Fin s)) :
    OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (witt_coordinate_family p y ξ m e o) = OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (witt_coordinate_family p y ξ m e' o) := by
  rcases o with _ | i
  · refine WittVector.ext fun n => ?_
    rw [truncated_witt_coeff, truncated_witt_coeff]
    split_ifs with hn
    · rcases n with _ | n
      · rfl
      · show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) =
          (if h : n < m then e' (⟨n, h⟩ : Fin m) else 0)
        split_ifs with hm
        · exact h n (by omega)
        · rfl
    · rfl
  · rfl

variable [Fact p.Prime] {H g : ℕ} {Φ : PolynomialGrowthFiltration K R s H} {y : R} {ξ : Fin s → R}

def graded_vanishing_step (E : WittPolynomialWitness p K Φ g y ξ) (m : ℕ) (e : ℕ → GradedVanishingFiltration R s m) (j : ℕ) : GradedVanishingFiltration R s m :=
  -C (E.u ^ p ^ (j + 1)) *
    (∑ i, C (aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ^ p ^ (j + 1)) *
        (witt_coordinate_family p y ξ m e (some i)).coeff (j + 1) +
      (witt_polynomial_eval p K (fun o => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (witt_coordinate_family p y ξ m e o)) E.P).coeff (j + 1))

def witt_vanishing_filtration (E : WittPolynomialWitness p K Φ g y ξ) (m : ℕ) : ℕ → GradedVanishingFiltration R s m :=
  recursive_sequence (graded_vanishing_step p E m)

theorem witt_term_eq_of_agree_below (E : WittPolynomialWitness p K Φ g y ξ) (m : ℕ) (e e' : ℕ → GradedVanishingFiltration R s m) (j : ℕ)
    (h : ∀ k < j, e k = e' k) : graded_vanishing_step p E m e j = graded_vanishing_step p E m e' j := by
  unfold graded_vanishing_step
  have ht : (fun o => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (witt_coordinate_family p y ξ m e o)) = fun o => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (witt_coordinate_family p y ξ m e' o) :=
    funext (witt_coordinate_comparison p y ξ h)
  rw [ht]
  rfl

theorem witt_coefficient_recursion (E : WittPolynomialWitness p K Φ g y ξ) (m j : ℕ) :
    witt_vanishing_filtration p E m j = graded_vanishing_step p E m (witt_vanishing_filtration p E m) j :=
  recursive_sequence_eq_step _ (witt_term_eq_of_agree_below p E m) j

theorem filtration_from_generators (hW : polynomial_relation_hypothesis p) (hT : polynomial_substitution_condition_26) [CharP R p] (E : WittPolynomialWitness p K Φ g y ξ)
    {α : ℕ} (hα : 8 * g ≤ α) (hg : 0 < g) {m : ℕ} (Ψ : Mri_100 (GradedVanishingFiltration R s m)) (h_mono_7 : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - relative_degree_index g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (e : ℕ → GradedVanishingFiltration R s m) {j : ℕ} (hj : j < m)
    (he : ∀ k < j, e k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (witt_polynomial_eval p K (fun o => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (witt_coordinate_family p y ξ m e o)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  obtain ⟨⟨Ψ₁, h_arg_9162, h_loc_21656⟩, hI₁, h_exists_185⟩ := hW (GradedVanishingFiltration R s m) Ψ α (j + 1) h_mono_7
  obtain ⟨⟨h_loc_7115, h_monic_41, h_arg_5062⟩, hI₀, -⟩ := hW (GradedVanishingFiltration R s m) Ψ 0 (j + 1) h_mono_7
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have h_loc_21811 : ∀ (γ : ℤ) w, witt_coefficient_condition Ψ γ (j + 1) w → w ∈ Ψ₁.F γ := fun γ w h => (h_loc_21656 γ w).2 (hI₁ γ w h).1
  have h_loc_18150 : ∀ (γ : ℤ) w, witt_coefficient_condition Ψ γ (j + 1) w → w ∈ h_loc_7115.F γ := fun γ w h => (h_arg_5062 γ w).2 (hI₀ γ w h).1
  have shift : ∀ (γ : ℤ) w, witt_coefficient_condition Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (h_loc_21656 _ w).2 ((hI₁ γ w h).2 h0)
  have h_loc_1561 : ∀ (γ : ℤ) w, w ∈ h_loc_7115.F γ → witt_coefficient_condition Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (h_arg_5062 γ w).1 h k hk
  have h_loc_19259 : ∀ (γ : ℤ) (t : GradedVanishingFiltration R s m), t ∈ Ψ.F γ →
      witt_coefficient_condition Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, witt_coefficient_condition Ψ 0 (j + 1) (algebraic_relation_of_cofinite_specializations p K (GradedVanishingFiltration R s m) r) := by
    intro r k _
    rw [zero_mul, algebraic_relation_of_cofinite_specializations, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    have hr : algebraMap K R (r.coeff k) ∈ Φ.F 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
    simpa using hC 0 _ hr
  have hc₁ : ∀ r, algebraic_relation_of_cofinite_specializations p K (GradedVanishingFiltration R s m) r ∈ Ψ₁.F 0 := fun r => h_loc_21811 0 _ (hcst r)
  have hc₀ : ∀ r, algebraic_relation_of_cofinite_specializations p K (GradedVanishingFiltration R s m) r ∈ h_loc_7115.F 0 := fun r => h_loc_18150 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Option (Fin s) → WittVector p (GradedVanishingFiltration R s m),
      ∀ o, a o = WittVector.teichmuller p (C (o.elim y ξ)) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Option (Fin s) → WittVector p (GradedVanishingFiltration R s m), ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (witt_coordinate_family p y ξ m e o)).coeff k :=
    ⟨_, fun _ => rfl⟩
  have h_loc_13200 : ∀ o, OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (witt_coordinate_family p y ξ m e o) = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh, truncated_witt_coeff, witt_coordinate_constant_coeff]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have integral_finset : ∀ o : Option (Fin s), C (o.elim y ξ) ∈ Ψ.F ((1 : ℕ) : ℤ) := by
    rintro (_ | i)
    · exact hC 1 y E.mem.1
    · exact hC 1 (ξ i) (E.mem.2.1 i)
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact h_loc_21811 _ _ (h_loc_19259 _ _ (integral_finset o))
  have ha₀ : ∀ o, a o ∈ h_loc_7115.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact h_loc_18150 _ _ (h_loc_19259 _ _ (integral_finset o))
  have h_le_4943 : ∀ (i : Fin s) (n : ℕ) (hn : n < m), (X (i, ⟨n, hn⟩) : GradedVanishingFiltration R s m) ∈
      Ψ.F ((α * (n + 1) - 3 * g : ℤ) * (p : ℤ) ^ (n + 1)) := by
    intro i n hn
    have hx := hX (i, ⟨n, hn⟩)
    dsimp only at hx
    refine h_mono_7 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) hx
    have : (3 * g : ℤ) ≤ (relative_degree_index g E.i₀ i : ℤ) := by
      unfold relative_degree_index; split_ifs <;> push_cast <;> omega
    linarith
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((3 * g : ℕ) : ℤ)) := by
    intro o
    refine (h_loc_21656 _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with matrix_comparison_of_local_data
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      rw [truncated_witt_coeff]
      split_ifs with hnj
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [witt_coordinate_none_succ_coeff           p y ξ e hnm]
          convert he n (by omega) using 2
          push_cast; ring
        · rw [witt_coordinate_coeff_succ           p y ξ e i hnm]
          convert h_le_4943 i n hnm using 2
          push_cast; ring
      · exact zero_mem _
  set c := algebraic_relation_of_cofinite_specializations p K (GradedVanishingFiltration R s m) with h_arg_3144
  have h_loc_5970 : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have h_lt_599 : (1 : ℤ) ≤ g := by exact_mod_cast hg
  have hg1 : ((g - 1 : ℕ) : ℤ) = g - 1 := by omega
  have h_loc_19801 : ((1 * (g - 1) : ℕ) : ℤ) = g - 1 := by omega
  have h3g : ((3 * g : ℕ) : ℤ) = 3 * g := by push_cast; ring
  have exists_weighted_homogeneous_monic_relation : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  obtain ⟨-, h_loc_874⟩ := hT (WittVector p K) (WittVector p (GradedVanishingFiltration R s m)) (Option (Fin s)) c Ψ₁ 1 (3 * g)
    (g - 1) a h E.P h_arg_9162 hc₁ (fun o => ⟨ha₁ o, hh₁ o⟩) exists_weighted_homogeneous_monic_relation
  have h_loc_23568 : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g - 1 →
      eval₂ c a Q ∈ h_loc_7115.F ((g - 1 : ℕ) : ℤ) := by
    intro Q hQ
    have h1 := (hT (WittVector p K) (WittVector p (GradedVanishingFiltration R s m)) (Option (Fin s)) c h_loc_7115 1 0 (g - 1) a 0 Q
      h_monic_41 hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
    rwa [one_mul] at h1
  have hP0 : (eval₂ c a E.P).coeff 0 = 0 := by
    have h1 := witt_eval_constant_coeff_1 p (IsScalarTower.toAlgHom K R (GradedVanishingFiltration R s m)) a (fun o => o.elim y ξ)
      (fun o => by rw [ha]; simp [MvPolynomial.algebraMap_eq]) E.P
    rw [E.zero, map_zero] at h1
    exact h1
  have hPa : eval₂ c a E.P ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) :=
    shift _ _ (h_loc_1561 _ _ (h_loc_23568 E.P exists_weighted_homogeneous_monic_relation)) hP0
  obtain ⟨tt, h_loc_16547⟩ : ∃ tt : Option (Fin s) → WittVector p (GradedVanishingFiltration R s m), ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o E.P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have h_loc_10913 : ∀ o, (pderiv o E.P).totalDegree ≤ g - 1 := fun o =>
    (total_degree_pderiv_le_of_le_succ o E.P).trans exists_weighted_homogeneous_monic_relation
  have h_loc_8756 : ∀ o, witt_coefficient_condition Ψ ((g - 1 : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [h_loc_16547]; exact h_loc_19259 _ _ (by simpa using h_loc_1561 _ _ (h_loc_23568 _ (h_loc_10913 o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o E.P) - tt o ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (h_loc_1561 _ _ (sub_mem (h_loc_23568 _ (h_loc_10913 o)) (h_loc_18150 _ _ (h_loc_8756 o)))) ?_
    show WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o E.P) - tt o) = 0
    rw [map_sub, h_loc_16547]
    exact sub_eq_zero.2 rfl
  obtain ⟨local_sq_error_cutoff_estimate, hp1, hp2, hp3, h_le_3848⟩ : ∃ local_sq_error_cutoff_estimate : Bool × Option (Option (Fin s)) → WittVector p (GradedVanishingFiltration R s m),
      local_sq_error_cutoff_estimate (false, none) = eval₂ c a E.P ∧
      local_sq_error_cutoff_estimate (true, none) = eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o ∧
      (∀ o, local_sq_error_cutoff_estimate (false, some o) = tt o * h o) ∧
      (∀ o, local_sq_error_cutoff_estimate (true, some o) = (eval₂ c a (pderiv o E.P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o)
        (eval₂ c a E.P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o E.P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) E.P = ∑ x, local_sq_error_cutoff_estimate x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun mul_vec_mem_valuation_ring => local_sq_error_cutoff_estimate (true, mul_vec_mem_valuation_ring)),
      Fintype.sum_option (fun mul_vec_mem_valuation_ring => local_sq_error_cutoff_estimate (false, mul_vec_mem_valuation_ring)), hp1, hp2]
    simp only [hp3, h_le_3848]
    have e1 : ∑ o, eval₂ c a (pderiv o E.P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o E.P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Option (Fin s)))),
      filtered_witt_bound p Ψ α (-(2 * g : ℤ)) (j + 1) (local_sq_error_cutoff_estimate x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (h_loc_21656 _ _).1 (h_arg_9162 (by linarith) hPa)
    · rw [hp3]
      exact (h_loc_21656 _ _).1 (h_arg_9162 (by linarith) (Ψ₁.mul (h_loc_21811 _ _ (h_loc_8756 o)) (hh₁ o)))
    · rw [hp2]; exact (h_loc_21656 _ _).1 (h_arg_9162 (by linarith) h_loc_874)
    · rw [h_le_3848]; exact (h_loc_21656 _ _).1 (h_arg_9162 (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have h_loc_3012 := h_exists_185 (-(2 * g : ℤ)) _ Finset.univ local_sq_error_cutoff_estimate hball (j + 1) (by omega) le_rfl
  have norm_kronecker_eq_mul : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ ≤ -(4 * g : ℤ) - 1 →
      w.coeff (j + 1) ∈ Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    refine h_mono_7 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) ((h_loc_21656 γ w).1 hw (j + 1) le_rfl)
    push_cast; linarith
  have h_loc_16179 : ∀ x, (local_sq_error_cutoff_estimate x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]; exact norm_kronecker_eq_mul _ _ hPa (by linarith)
    · rw [hp3, h_loc_16547, MultivariatePolynomial_2.teichmuller_mul_coeff_2]
      simp [hh, truncated_witt_coeff]
    · rw [hp2]; exact norm_kronecker_eq_mul _ _ h_loc_874 (by linarith)
    · rw [h_le_3848]; exact norm_kronecker_eq_mul _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by linarith)
  have hle : ((-(2 * g : ℤ)) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      (α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) (pow_nonneg hp _)
  have h_le_6154 : (∑ x, local_sq_error_cutoff_estimate x).coeff (j + 1) - ∑ x, (local_sq_error_cutoff_estimate x).coeff (j + 1) + ∑ x, (local_sq_error_cutoff_estimate x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) :=
    add_mem (h_mono_7 hle h_loc_3012) (sum_mem fun x _ => h_loc_16179 x)
  rw [sub_add_cancel] at h_le_6154
  show (eval₂ c (fun o => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (witt_coordinate_family p y ξ m e o)) E.P).coeff (j + 1) ∈ _
  rw [show (fun o => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (witt_coordinate_family p y ξ m e o)) = a + h from funext h_loc_13200, hsum]
  exact h_le_6154

theorem witt_filtration_map_bound (hW : polynomial_relation_hypothesis p) (hT : polynomial_substitution_condition_26) [CharP R p] (E : WittPolynomialWitness p K Φ g y ξ)
    (hg : 0 < g) {α : ℕ} (hα : 8 * g ≤ α) {m : ℕ} (Ψ : Mri_100 (GradedVanishingFiltration R s m)) (h_mono_7 : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - relative_degree_index g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * witt_vanishing_filtration p E m j ∈
      Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hc0 : ∀ r, ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) r ∈ Φ.F 0 := by
    intro r
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ Φ.one
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i)
    exacts [E.mem.1, E.mem.2.1 i]
  have exists_weighted_homogeneous_monic_relation : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  have h_loc_13041 : ∀ o, aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P) ∈ Φ.F (g - 1) :=
    fun o => eval_mem_growth_filtration Φ _ hc0 _ exists_ad_nilpotent_eigenvector_of_row_pairings ((total_degree_pderiv_le_of_le_succ o E.P).trans exists_weighted_homogeneous_monic_relation)
  have hg' : 1 + (g - 1) = g := by omega
  have hM : E.M ∈ Φ.F g := by
    have := Φ.mul E.mem.2.2.1 (h_loc_13041 (some E.i₀))
    rw [hg'] at this
    exact neg_mem this
  have h_loc_10984 : E.M * E.M' = 1 := by
    simp only [WittPolynomialWitness.M, WittPolynomialWitness.M']
    linear_combination
      (E.u' * aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * E.hu + E.hu'
  have he : ∀ k < j, witt_vanishing_filtration p E m k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1)) := by
    intro k hk
    have h3 := Ψ.mul (hC _ _ (pow_mem_growth_filtration Φ hM (p ^ (k + 1)))) (ih k hk (by omega))
    rw [← mul_assoc, ← map_mul, ← mul_pow, h_loc_10984, one_pow, map_one, one_mul] at h3
    refine h_mono_7 (le_of_eq ?_) h3
    push_cast; ring
  have hr := filtration_from_generators p hW hT E hα hg Ψ h_mono_7 hC hX (witt_vanishing_filtration p E m) hj he
  have hlo_102 : E.M' ^ p ^ (j + 1) * E.u ^ p ^ (j + 1) = (-E.u') ^ p ^ (j + 1) := by
    rw [← mul_pow]
    congr 1
    simp only [WittPolynomialWitness.M']
    linear_combination (-E.u') * E.hu
  rw [witt_coefficient_recursion, graded_vanishing_step, ← mul_assoc, mul_neg, ← map_mul, hlo_102,
    mul_add (-C ((-E.u') ^ p ^ (j + 1))), Finset.mul_sum]
  refine add_mem (sum_mem fun i _ => ?_) ?_
  · rw [witt_coordinate_coeff_succ p y ξ _ i hj, neg_mul, ← mul_assoc, ← map_mul, ← mul_pow]
    refine neg_mem ?_
    have hx := hX (i, ⟨j, hj⟩)
    dsimp only at hx
    by_cases hi : i = E.i₀
    · have h1 : -E.u' * aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) = -1 := by
        rw [hi, neg_mul, E.hu']
      rw [h1]
      have h_loc_20398 : relative_degree_index g E.i₀ i = 4 * g := by simp [relative_degree_index, hi]
      rw [h_loc_20398] at hx
      refine h_mono_7 (le_of_eq ?_) (Ψ.mul (hC _ _ (pow_mem_growth_filtration Φ (neg_mem Φ.one) (p ^ (j + 1)))) hx)
      push_cast; ring
    · have h1 : -E.u' * aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ∈ Φ.F g := by
        have := Φ.mul (neg_mem E.mem.2.2.2) (h_loc_13041 (some i))
        rwa [hg'] at this
      have h_loc_3239 : relative_degree_index g E.i₀ i = 8 * g := by simp [relative_degree_index, hi]
      rw [h_loc_3239] at hx
      refine h_mono_7 ?_ (Ψ.mul (hC _ _ (pow_mem_growth_filtration Φ h1 (p ^ (j + 1)))) hx)
      push_cast
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ g by positivity) (pow_nonneg hp (j + 1))]
  · rw [neg_mul]
    refine neg_mem (h_mono_7 (le_of_eq ?_)
      (Ψ.mul (hC _ _ (pow_mem_growth_filtration Φ (neg_mem E.mem.2.2.2) (p ^ (j + 1)))) hr))
    push_cast; ring

theorem witt_lift_of_constant_coeff [CharP K p] (hL : witt_eval_coefficient_formula p) (E : WittPolynomialWitness p K Φ g y ξ) {m : ℕ} {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hrel : ∀ j ≤ m, (witt_polynomial_eval p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0)
    (j : ℕ) (hj : j < m) :
    Y.coeff (j + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (witt_vanishing_filtration p E m j) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨φ, hφ⟩ : ∃ φ : GradedVanishingFiltration R s m →+* A,
      φ = eval₂Hom f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) := ⟨_, rfl⟩
  have h_loc_1601 : ∀ Q, eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) Q = φ Q := by
    intro Q; rw [hφ, coe_eval₂Hom]
  have h_loc_18825 : ∀ r, φ (C r) = f r := fun r => by rw [← h_loc_1601, eval₂_C]; rfl
  have h_loc_6306 : ∀ v, φ (X v) = (x v.1).coeff ((v.2 : ℕ) + 1) := fun v => by rw [← h_loc_1601, eval₂_X]
  have is_unit_of_matrix_base_change : ∀ w : WittVector p K, WittVector.map φ (algebraic_relation_of_cofinite_specializations p K (GradedVanishingFiltration R s m) w) = algebraic_relation_of_cofinite_specializations p K A w := by
    intro w; refine WittVector.ext fun n => ?_
    rw [algebraic_relation_of_cofinite_specializations, algebraic_relation_of_cofinite_specializations, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, h_loc_18825, AlgHom.commutes]
  have analytic_polynomial_condition_of_special_linear : ∀ o : Option (Fin s), (o.elim Y x).coeff 0 = f (o.elim y ξ) := by
    rintro (_ | i)
    exacts [hY, hx i]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have h_loc_19329 : ∀ o, OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (o.elim Y x) =
      WittVector.map φ (OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (witt_coordinate_family p y ξ m (witt_vanishing_filtration p E m) o)) := by
    intro o; refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, truncated_witt_coeff, truncated_witt_coeff]
    split_ifs with hn
    · rcases n with _ | n
      · rw [witt_coordinate_constant_coeff, h_loc_18825, analytic_polynomial_condition_of_special_linear]
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [witt_coordinate_none_succ_coeff           p y ξ _ hnm, ← h_loc_1601]
          exact ih n (by omega) hnm
        · rw [witt_coordinate_coeff_succ           p y ξ _ i hnm, h_loc_6306]
          rfl
    · rw [map_zero]
  have coefficient_linear_map_3 := hL (WittVector p K) A (Option (Fin s)) (algebraic_relation_of_cofinite_specializations p K A) (fun o => o.elim Y x) E.P j
  beta_reduce at coefficient_linear_map_3
  rw [show (eval₂ (algebraic_relation_of_cofinite_specializations p K A) (fun o => o.elim Y x) E.P).coeff (j + 1) = 0 from hrel (j + 1) hj] at coefficient_linear_map_3
  have trace_bound_of_entry_bounds : eval₂ (algebraic_relation_of_cofinite_specializations p K A) (fun o => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (o.elim Y x)) E.P = WittVector.map φ
      (eval₂ (algebraic_relation_of_cofinite_specializations p K (GradedVanishingFiltration R s m)) (fun o => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j (witt_coordinate_family p y ξ m (witt_vanishing_filtration p E m) o)) E.P) := by
    rw [eval₂_comp_left]
    congr 1
    · exact (RingHom.ext is_unit_of_matrix_base_change).symm
    · funext o; exact h_loc_19329 o
  have h_loc_9611 : ∀ o, (eval₂ (algebraic_relation_of_cofinite_specializations p K A) (fun o => o.elim Y x) (pderiv o E.P)).coeff 0 =
      f (aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)) := fun o =>
    witt_eval_constant_coeff_1 p f _ _ analytic_polynomial_condition_of_special_linear _
  rw [trace_bound_of_entry_bounds, WittVector.map_coeff, Fintype.sum_option] at coefficient_linear_map_3
  simp only [h_loc_9611, Option.elim_none, Option.elim_some] at coefficient_linear_map_3
  have hq : (f E.u * f (aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))) ^
      p ^ (j + 1) = 1 := by
    rw [← map_mul, E.hu, map_one, one_pow]
  rw [witt_coefficient_recursion, graded_vanishing_step, h_loc_1601]
  unfold witt_polynomial_eval
  simp only [map_mul, map_neg, map_add, map_sum, map_pow, h_loc_18825]
  simp only [witt_coordinate_coeff_succ p y ξ _ _ hj, h_loc_6306]
  linear_combination (-(f E.u) ^ p ^ (j + 1)) * coefficient_linear_map_3 + (-Y.coeff (j + 1)) * hq

end Witt

end polynomial_degree_condition_3

open MvPolynomial polynomial_degree_condition_3 in
theorem polynomial_relation_prime_char : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], has_polynomial_relation p K := by
  intro p _ K _ _ hW hT hL hC s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => witt_vanishing_filtration p E m j, fun α hα j => ?_, fun A _ _ f Y x hY hx hrel j =>
    witt_lift_of_constant_coeff p hL E f Y x hY hx hrel j j.2⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b
    refine ⟨fun _ => Subsingleton.elim _ _, ?_⟩
    convert zero_mem (Φ.F _) using 2
  have : CharP R p := charP_of_injective_algebraMap (algebraMap K R).injective p
  obtain ⟨Ψ, h_mono_7, hΨ, h_loc_20219, h_loc_14330⟩ := hC s H m g α R Φ E.i₀
  exact (hΨ _ _).1 (witt_filtration_map_bound p hW hT E hg hα Ψ h_mono_7 h_loc_20219 h_loc_14330 j j.2)

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
