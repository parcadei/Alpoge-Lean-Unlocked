module
public import P.Value_M15303
public import P.FinitePolynomialSystemEstimate_M34476

@[expose] public section

noncomputable section
namespace Corollaries_1.PolynomialAdjoin
open MvPolynomial w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.polynomial_relation_condition_1

namespace polynomial_abs_bound

theorem eval_affine_line_3 {Ω : Type} [CommRing Ω] {m : ℕ} (c : Fin m → ℕ) (P : MvPolynomial (Fin (m + 1)) ℤ)
    (u : Fin m → Ω) (t : Ω) :
    (finite_polynomial_system_estimate c P).eval₂ (aeval u).toRingHom t = aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) P := by
  have h : (Polynomial.eval₂RingHom (aeval u).toRingHom t).comp (weighted_univariate_substitution c) =
      (aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun k => ?_) fun j => ?_
    · simp
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp [substitution_eq_polynomial_estimate, polynomial_specialization_variable_zero]
      · simp [substitution_eq_polynomial_estimate, substitution_succ_variable, mul_comm]
  exact RingHom.congr_fun h P

theorem sized_iff_degree_and_height {σ : Type} (g : ℕ) (h : ℝ) (P : MvPolynomial σ ℤ) :
    Sized_1 g h P ↔ P.totalDegree ≤ g ∧ (coefficient_height P : ℝ) ≤ Real.exp h := by
  unfold Sized_1 coefficient_height
  push_cast [Nat.cast_natAbs, Int.cast_abs]
  rfl

theorem coefficient_height_aeval_le {σ τ : Type} (w : σ → MvPolynomial τ ℤ) {B d : ℕ} (hB : 1 ≤ B)
    (hw : ∀ k, coefficient_height (w k) ≤ B) (P : MvPolynomial σ ℤ) (hP : P.totalDegree ≤ d) :
    coefficient_height (aeval w P) ≤ coefficient_height P * B ^ d := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coefficient_height_sum_le_2 _ _).trans ?_
  rw [coefficient_height, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (coefficient_height_mul_le _ _).trans (Nat.mul_le_mul (by rw [C_apply, coefficient_height_monomial_le]) ?_)
  refine (coefficient_height_prod_le _ _).trans ?_
  calc ∏ k ∈ a.support, coefficient_height (w k ^ a k) ≤ ∏ k ∈ a.support, B ^ a k :=
        Finset.prod_le_prod fun k _ => (coefficient_height_pow_le _ _).trans (Nat.pow_le_pow_left (hw k) _)
    _ = B ^ (a.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ B ^ d := Nat.pow_le_pow_right hB ((le_totalDegree ha).trans hP)

theorem split_coeff_degree_height_bounds {s : ℕ} (f : MvPolynomial (Fin (s + 1)) ℤ) (k : ℕ) :
    ((finSuccEquiv ℤ s f).coeff k).totalDegree ≤ f.totalDegree ∧
      coefficient_height ((finSuccEquiv ℤ s f).coeff k) ≤ coefficient_height f := by
  classical
  refine ⟨?_, ?_⟩
  · by_cases h : (finSuccEquiv ℤ s f).coeff k = 0
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
    · exact (Nat.le_add_right _ _).trans (totalDegree_coeff_finSuccEquiv_add_le f k h)
  · have hinj : Function.Injective (Finsupp.cons k : (Fin s →₀ ℕ) → Fin (s + 1) →₀ ℕ) := fun m m' h => by
      simpa using congrArg Finsupp.tail h
    unfold coefficient_height
    calc ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support, (((finSuccEquiv ℤ s f).coeff k).coeff m).natAbs
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩, (f.coeff m).natAbs := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun m _ => by rw [finSuccEquiv_coeff_coeff]; rfl
      _ ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rw [mem_support_iff] at hm' ⊢
          rwa [finSuccEquiv_coeff_coeff] at hm'

theorem shear_coeff_degree_height_bounds {m g : ℕ} (c : Fin m → ℕ) (hc : ∀ i, c i ≤ g) (P : MvPolynomial (Fin (m + 1)) ℤ)
    (hP : P.totalDegree ≤ g) : (finite_polynomial_system_estimate c P).natDegree ≤ g ∧ ∀ j, ((finite_polynomial_system_estimate c P).coeff j).totalDegree ≤ g ∧
      coefficient_height ((finite_polynomial_system_estimate c P).coeff j) ≤ coefficient_height P * (g + 1) ^ g := by
  have exists_weighted_homogeneous_monic_relation := (total_degree_aeval_int_le _ (total_degree_shear_le_one c) P).trans hP
  have hw : ∀ j, coefficient_height (Fin.cases (X 0) (fun i => X i.succ + C (c i : ℤ) * X 0) j :
      MvPolynomial (Fin (m + 1)) ℤ) ≤ g + 1 := by
    refine Fin.cases ?_ (fun i => ?_)
    · simp only [Fin.cases_zero]
      rw [coefficient_height_X]
      omega
    · simp only [Fin.cases_succ]
      refine (coefficient_height_add_le _ _).trans ?_
      rw [coefficient_height_X, C_mul_X_eq_monomial, coefficient_height_monomial_le, Int.natAbs_natCast]
      have := hc i
      omega
  refine ⟨?_, fun j => ⟨(split_coeff_degree_height_bounds _ j).1.trans exists_weighted_homogeneous_monic_relation, (split_coeff_degree_height_bounds _ j).2.trans
    (coefficient_height_aeval_le _ (by omega) hw P hP)⟩⟩
  rw [finite_polynomial_system_estimate, natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree _ 0).trans exists_weighted_homogeneous_monic_relation

theorem det_degree_and_height_bound {σ : Type} {n D : ℕ} {A : ℝ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (hM : ∀ i j, (M i j).totalDegree ≤ D ∧ (coefficient_height (M i j) : ℝ) ≤ A) :
    M.det.totalDegree ≤ n * D ∧ (coefficient_height M.det : ℝ) ≤ n.factorial * A ^ n := by
  have hs : ∀ (v : ℤˣ) (x : MvPolynomial σ ℤ), (v • x).totalDegree = x.totalDegree ∧ coefficient_height (v • x) = coefficient_height x := by
    intro v x
    rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp [coefficient_height_neg, totalDegree_neg]
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => ?_), ?_⟩
  · rw [(hs _ _).1]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (p i) i).totalDegree ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ => (hM _ _).1
      _ = n * D := by simp
  · have h1 : (coefficient_height (∑ p : Equiv.Perm (Fin n), Equiv.Perm.sign p • ∏ i, M (p i) i) : ℝ) ≤
        ∑ p : Equiv.Perm (Fin n), ((∏ i, coefficient_height (M (p i) i) : ℕ) : ℝ) := by
      exact_mod_cast (coefficient_height_sum_le_2 _ _).trans (Finset.sum_le_sum fun p _ => by
        rw [(hs _ _).2]; exact coefficient_height_prod_le _ _)
    refine h1.trans ?_
    calc ∑ p : Equiv.Perm (Fin n), ((∏ i, coefficient_height (M (p i) i) : ℕ) : ℝ) ≤ ∑ _p : Equiv.Perm (Fin n), A ^ n :=
          Finset.sum_le_sum fun p _ => by
            push_cast
            calc ∏ i, (coefficient_height (M (p i) i) : ℝ) ≤ ∏ _i : Fin n, A :=
                  Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => (hM _ _).2
              _ = A ^ n := by simp
      _ = n.factorial * A ^ n := by simp [Fintype.card_perm]

theorem sylvester_entry_degree_bound {R : Type} [CommRing R] (f q : Polynomial R) (m n : ℕ) (i j : Fin (m + n)) :
    ∃ k, Polynomial.sylvester f q m n i j = f.coeff k ∨ Polynomial.sylvester f q m n i j = q.coeff k ∨
      Polynomial.sylvester f q m n i j = 0 := by
  unfold Polynomial.sylvester
  simp only [Matrix.of_apply]
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · simp only [Fin.addCases_left]
    split_ifs
    · exact ⟨_, Or.inr (Or.inl rfl)⟩
    · exact ⟨0, Or.inr (Or.inr rfl)⟩
  · simp only [Fin.addCases_right]
    split_ifs
    · exact ⟨_, Or.inl rfl⟩
    · exact ⟨0, Or.inr (Or.inr rfl)⟩

theorem finite_scale_estimate {G G' : ℕ → ℕ} (hL : w_arith.V.EffectiveForm_1.Lift G G') (g : ℕ) : (g + 1) ^ g ≤ G' g ∧ 2 * g * g ≤ G' g ∧
    2 * g ≤ G' g ∧ (2 * g).factorial * ((g + 1) * (g * g + 1) ^ g * (g + 1) ^ g) ^ (2 * g) ≤ G' g := by
  have hG := hL.1
  have h0 : g ≤ G^[2] g := hG.le_iterate_of_growth 2 g
  have h1 : 1 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_majorant g)
  have h2 : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_majorant g)
  have a1 : g + 1 ≤ G^[3] g := hG.lev_100 h0 h1
  have a2 : 2 * g ≤ G^[3] g := hG.mat_101 h2 h0
  have a3 : g * g ≤ G^[3] g := hG.mat_101 h0 h0
  have evr_100 : (g + 1) ^ g ≤ G^[4] g := hG.pow_le_span_bounded_monomials a1 (hG.up h0 (by norm_num))
  have blm_100 : g * g + 1 ≤ G^[4] g := hG.lev_100 a3 (hG.up h1 (by norm_num))
  have def_100 : 2 * g * g ≤ G^[4] g := hG.mat_101 a2 (hG.up h0 (by norm_num))
  have par_102 : (2 * g).factorial ≤ G^[4] g := hG.factorial_mul_exp_pow_le a2
  have c1 : (g * g + 1) ^ g ≤ G^[5] g := hG.pow_le_span_bounded_monomials blm_100 (hG.up h0 (by norm_num))
  have d1 : (g + 1) * (g * g + 1) ^ g ≤ G^[6] g := hG.mat_101 (hG.up a1 (by norm_num)) c1
  have e1 : (g + 1) * (g * g + 1) ^ g * (g + 1) ^ g ≤ G^[7] g := hG.mat_101 d1 (hG.up evr_100 (by norm_num))
  have f1 : ((g + 1) * (g * g + 1) ^ g * (g + 1) ^ g) ^ (2 * g) ≤ G^[8] g := hG.pow_le_span_bounded_monomials e1 (hG.up a2 (by norm_num))
  have g1 := hG.mat_101 (hG.up par_102 (by norm_num)) f1
  exact ⟨hL.le evr_100 (by norm_num), hL.le def_100 (by norm_num), hL.le a2 (by norm_num), hL.le g1 (by norm_num)⟩

theorem weighted_sum_degree_and_height_bound {m g : ℕ} {h : ℝ} (φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ) (hφ : ∀ k, Sized_1 g h (φ k))
    {l : ℕ} (hl : l ≤ g * g) : (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k).totalDegree ≤ g ∧
      (coefficient_height (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k) : ℝ) ≤ g * (g * g + 1) ^ g * Real.exp h := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_), ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact ((sized_iff_degree_and_height _ _ _).1 (hφ k)).1
  · have hk : ∀ k : Fin g, coefficient_height (C ((l : ℤ) ^ (k : ℕ)) * φ k) ≤ (g * g + 1) ^ g * coefficient_height (φ k) := fun k => by
      refine (coefficient_height_mul_le _ _).trans (Nat.mul_le_mul_right _ ?_)
      rw [C_apply, coefficient_height_monomial_le, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) k.2.le)
    have hsum : (coefficient_height (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k) : ℝ) ≤
        ∑ k : Fin g, (((g * g + 1) ^ g * coefficient_height (φ k) : ℕ) : ℝ) := by
      exact_mod_cast (coefficient_height_sum_le_2 _ _).trans (Finset.sum_le_sum fun k _ => hk k)
    refine hsum.trans ?_
    calc ∑ k : Fin g, (((g * g + 1) ^ g * coefficient_height (φ k) : ℕ) : ℝ) ≤ ∑ _k : Fin g, ((g * g + 1) ^ g * Real.exp h : ℝ) :=
          Finset.sum_le_sum fun k _ => by
            push_cast
            exact mul_le_mul_of_nonneg_left ((sized_iff_degree_and_height _ _ _).1 (hφ k)).2 (by positivity)
      _ = g * (g * g + 1) ^ g * Real.exp h := by simp [mul_assoc]

end polynomial_abs_bound

open polynomial_abs_bound in
theorem effective_form_of_lift : ∀ (G G' : ℕ → ℕ), w_arith.V.EffectiveForm_1.Lift G G' → polynomial_abs_bound G' := by
  intro G G' hG g m h I hm hh hI eva_108
  classical
  obtain ⟨f₀, h_arg_8825, hf₀⟩ := eva_108
  have exists_weighted_homogeneous_monic_relation : ∀ f ∈ I, f.totalDegree ≤ g := fun f hf => ((sized_iff_degree_and_height _ _ _).1 (hI f hf)).1
  obtain ⟨c, a, hc, ha, hlead⟩ := exists_nonzero_constant_leading_coeff f₀ hf₀
  have hcg : ∀ i, c i ≤ g := fun i => (hc i).trans (exists_weighted_homogeneous_monic_relation f₀ h_arg_8825)
  obtain ⟨L1, L2, period_coordinate_list, exponential_coordinate_list⟩ := finite_scale_estimate hG g
  set K : ℕ := (g + 1) * (g * g + 1) ^ g * (g + 1) ^ g with hK
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (by positivity)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 1 ≤ Real.exp h := Real.one_le_exp hh
  set F := finite_polynomial_system_estimate c f₀ with hF
  have hFs := shear_coeff_degree_height_bounds c hcg f₀ (exists_weighted_homogeneous_monic_relation f₀ h_arg_8825)
  have hFc : ∀ j, (F.coeff j).totalDegree ≤ g ∧ (coefficient_height (F.coeff j) : ℝ) ≤ (g + 1) ^ g * Real.exp h := fun j => by
    refine ⟨(hFs.2 j).1, ?_⟩
    have h1 : (coefficient_height (F.coeff j) : ℝ) ≤ (coefficient_height f₀ : ℝ) * (g + 1) ^ g := by exact_mod_cast (hFs.2 j).2
    have h2 := ((sized_iff_degree_and_height _ _ _).1 (hI f₀ h_arg_8825)).2
    nlinarith [pow_pos (show (0 : ℝ) < g + 1 by positivity) g]
  let H : (Fin g → MvPolynomial (Fin (m + 1)) ℤ) → ℕ → Polynomial (MvPolynomial (Fin m) ℤ) :=
    fun φ l => finite_polynomial_system_estimate c (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k)
  have hHs : ∀ φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ, (∀ k, φ k ∈ I) → ∀ l ≤ g * g, (H φ l).natDegree ≤ g ∧
      ∀ j, ((H φ l).coeff j).totalDegree ≤ g ∧ (coefficient_height ((H φ l).coeff j) : ℝ) ≤ K * Real.exp h := by
    intro φ hφ l hl
    obtain ⟨h_loc_3705, h_le_3344⟩ := weighted_sum_degree_and_height_bound φ (fun k => hI _ (hφ k)) hl
    have hs := shear_coeff_degree_height_bounds c hcg _ h_loc_3705
    refine ⟨hs.1, fun j => ⟨(hs.2 j).1, ?_⟩⟩
    have h1 : (coefficient_height ((H φ l).coeff j) : ℝ) ≤ (coefficient_height (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k) : ℝ) * (g + 1) ^ g := by
      exact_mod_cast (hs.2 j).2
    have h2 : (g : ℝ) * (g * g + 1) ^ g * Real.exp h * (g + 1) ^ g ≤ K * Real.exp h := by
      rw [hK]
      push_cast
      have : (g : ℝ) ≤ g + 1 := by linarith
      have hp : (0 : ℝ) ≤ (g * g + 1) ^ g * (g + 1) ^ g * Real.exp h := by positivity
      nlinarith
    exact h1.trans ((mul_le_mul_of_nonneg_right h_le_3344 (by positivity)).trans h2)
  let I' : Set (MvPolynomial (Fin m) ℤ) := {R | ∃ φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ, (∀ k, φ k ∈ I) ∧
    ∃ l ≤ g * g, R = Polynomial.resultant F (H φ l) F.natDegree g}
  refine ⟨c, F, a, I', hcg, ha, hlead, hFs.1, fun j => ?_, ?_, fun Ω _ _ u => ⟨?_, fun h_mem_2487 hu => ?_⟩⟩
  ·
    rw [sized_iff_degree_and_height]
    refine ⟨(hFc j).1, (hFc j).2.trans ?_⟩
    rw [Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : ((g + 1) ^ g : ℝ) ≤ G' g := by exact_mod_cast L1
    exact this.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  ·
    rintro R ⟨φ, hφ, l, hl, rfl⟩
    rw [sized_iff_degree_and_height]
    have hA : (0 : ℝ) ≤ K * Real.exp h := by positivity
    have h_loc_17063 := det_degree_and_height_bound (Polynomial.sylvester F (H φ l) F.natDegree g) (D := g) (A := K * Real.exp h)
      fun i j => by
        obtain ⟨k, hk | hk | hk⟩ := sylvester_entry_degree_bound F (H φ l) F.natDegree g i j <;> rw [hk]
        · refine ⟨(hFc k).1, (hFc k).2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
          rw [hK]
          push_cast
          have h1 : (1 : ℝ) ≤ (g + 1) * (g * g + 1) ^ g := one_le_mul_of_one_le_of_one_le (by linarith)
            (one_le_pow₀ (by nlinarith))
          nlinarith [pow_pos (show (0 : ℝ) < g + 1 by positivity) g]
        · exact (hHs φ hφ l hl).2 k
        · exact ⟨by simp, by simpa [coefficient_height_zero] using hA⟩
    have hn : F.natDegree ≤ g := hFs.1
    refine ⟨h_loc_17063.1.trans (le_trans (by nlinarith) L2), ?_⟩
    have polynomial_height_condition_holds_8 : (1 : ℝ) ≤ K * Real.exp h := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hK1) parabolic_lie_automorphism_exp_of_nilpotent_ad
    calc (coefficient_height (Polynomial.resultant F (H φ l) F.natDegree g) : ℝ)
        ≤ (F.natDegree + g).factorial * (K * Real.exp h) ^ (F.natDegree + g) := h_loc_17063.2
      _ ≤ (2 * g).factorial * (K * Real.exp h) ^ (2 * g) := by
          refine mul_le_mul (by exact_mod_cast Nat.factorial_le (by omega)) (pow_le_pow_right₀ polynomial_height_condition_holds_8 (by omega))
            (by positivity) (by positivity)
      _ = ((2 * g).factorial * K ^ (2 * g) : ℕ) * Real.exp (2 * g * h) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          push_cast
          ring_nf
      _ ≤ Real.exp (G' g) * Real.exp (G' g * h) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
          · have : (((2 * g).factorial * K ^ (2 * g) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast exponential_coordinate_list
            exact this.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
          · have : ((2 * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast period_coordinate_list
            push_cast at this
            nlinarith
      _ = Real.exp (G' g * (1 + h)) := by rw [← Real.exp_add]; ring_nf
  ·
    intro t ht
    have hF0 : F.eval₂ (aeval u).toRingHom t = 0 := by
      rw [hF, eval_affine_line_3]
      exact ht f₀ h_arg_8825
    refine ⟨?_, hF0⟩
    rintro R ⟨φ, hφ, l, hl, rfl⟩
    have hnd : F.natDegree ≠ 0 := by
      intro h0
      have hc0 : F.coeff 0 = C a := by rw [← hlead, Polynomial.leadingCoeff, h0]
      have : F.eval₂ (aeval u).toRingHom t = (a : Ω) := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C, hc0]
        simp
      exact ha (by exact_mod_cast this.symm.trans hF0)
    have h_loc_19150 : (H φ l).eval₂ (aeval u).toRingHom t = 0 := by
      simp only [H]
      rw [eval_affine_line_3, map_sum]
      exact Finset.sum_eq_zero fun k _ => by rw [map_mul, ht (φ k) (hφ k), mul_zero]
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (m := F.natDegree) (n := g)
      (F.map (aeval u).toRingHom) ((H φ l).map (aeval u).toRingHom) Polynomial.natDegree_map_le
      (Polynomial.natDegree_map_le.trans (hHs φ hφ l hl).1) (Or.inl hnd)
    have exi_115 := congrArg (Polynomial.eval t) hpq
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval_map, hF0,
      h_loc_19150, Polynomial.eval_C, Polynomial.resultant_map_map] at exi_115
    simpa using exi_115.symm
  ·
    by_contra hno
    have hψ : ∀ t : Ω, ∃ f ∈ I, aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) f ≠ 0 := by
      intro t
      by_contra h'
      exact hno ⟨t, fun f hf => not_not.1 fun eva_108 => h' ⟨f, hf, eva_108⟩⟩
    choose ψ h_loc_24539 h_ne_zero_999 using hψ
    set h_loc_8038 := (aeval u : MvPolynomial (Fin m) ℤ →ₐ[ℤ] Ω).toRingHom with h_mem_525
    have hlc : h_loc_8038 F.leadingCoeff ≠ 0 := by
      rw [hlead]
      simpa [h_loc_8038] using ha
    have h_loc_7297 : (F.map h_loc_8038).natDegree = F.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc
    have h_ne_zero_568 : F.map h_loc_8038 ≠ 0 := fun h0 => hlc (by
      have := Polynomial.coeff_map (p := F) h_loc_8038 F.natDegree
      rw [h0, Polynomial.coeff_zero] at this
      exact this.symm)
    set S := (F.map h_loc_8038).roots.toFinset with hS
    have h_mem_2392 : S.card ≤ g := (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (h_loc_7297 ▸ hFs.1))
    let φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ := fun k =>
      if hk : (k : ℕ) < S.card then ψ (S.equivFin.symm ⟨k, hk⟩) else f₀
    have h_loc_17302 : ∀ k, φ k ∈ I := fun k => by
      simp only [φ]
      split_ifs
      exacts [h_loc_24539 _, h_arg_8825]
    have hlo_102 : ∀ t ∈ S, ∃ k : Fin g, aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) (φ k) ≠ 0 := by
      intro t ht
      refine ⟨⟨S.equivFin ⟨t, ht⟩, (S.equivFin ⟨t, ht⟩).2.trans_le h_mem_2392⟩, ?_⟩
      simp only [φ, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      exact h_ne_zero_999 t
    let V : Ω → Polynomial Ω := fun t => ∑ k : Fin g,
      Polynomial.C (aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) (φ k)) * Polynomial.X ^ (k : ℕ)
    have hV : ∀ (t : Ω) (l : ℕ), (H φ l).eval₂ h_loc_8038 t = (V t).eval (l : Ω) := by
      intro t l
      simp only [H, V, h_loc_8038]
      rw [eval_affine_line_3, map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, aeval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
      congr 1
      simp
    have h_ne_zero_681 : ∀ t ∈ S, V t ≠ 0 := by
      intro t ht hV0
      obtain ⟨k, hk⟩ := hlo_102 t ht
      apply hk
      have := congrArg (fun p => Polynomial.coeff p (k : ℕ)) hV0
      simp only [V, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [Fin.val_ne_of_ne hj.symm])
        (fun h => absurd (Finset.mem_univ k) h)] at this
      simpa using this
    have h_le_6842 : ∀ t ∈ S, (V t).natDegree ≤ g := fun t ht =>
      ((Polynomial.natDegree_lt_iff_degree_lt (h_ne_zero_681 t ht)).2 (Polynomial.degree_sum_fin_lt _)).le
    let B : Finset Ω := S.biUnion fun t => (V t).roots.toFinset
    have hB : B.card ≤ g * g := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ t ∈ S, (V t).roots.toFinset.card ≤ ∑ _t ∈ S, g := Finset.sum_le_sum fun t ht =>
            (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (h_le_6842 t ht))
        _ = S.card * g := by simp
        _ ≤ g * g := Nat.mul_le_mul_right _ h_mem_2392
    let Λ : Finset Ω := (Finset.range (g * g + 1)).image fun l : ℕ => (l : Ω)
    have hΛ : Λ.card = g * g + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    obtain ⟨x, h_ne_zero_1237, hxB⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B) (t := Λ) (by omega)
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h_ne_zero_1237
    have hl' : l ≤ g * g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hR := hu _ ⟨φ, h_loc_17302, l, hl', rfl⟩
    have hR' : Polynomial.resultant (F.map h_loc_8038) ((H φ l).map h_loc_8038) (F.map h_loc_8038).natDegree g = 0 := by
      rw [h_loc_7297, Polynomial.resultant_map_map]
      exact hR
    rw [Polynomial.resultant_eq_prod_eval _ _ _ (Polynomial.natDegree_map_le.trans (hHs φ h_loc_17302 l hl').1)
      (IsAlgClosed.splits _)] at hR'
    rcases mul_eq_zero.1 hR' with h1 | h1
    · exact pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.2 h_ne_zero_568) h1
    · obtain ⟨t, ht, house_zero_2⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h1)
      rw [Polynomial.eval_map, hV] at house_zero_2
      have htS : t ∈ S := Multiset.mem_toFinset.2 ht
      exact hxB (Finset.mem_biUnion.2 ⟨t, htS, Multiset.mem_toFinset.2 ((Polynomial.mem_roots (h_ne_zero_681 t htS)).2 house_zero_2)⟩)

end Corollaries_1.PolynomialAdjoin
