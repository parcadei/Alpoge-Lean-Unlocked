import P.FrobeniusSubstitutionBound_M52354
import P.ConeEstimateOfSmulClosed_M05413
import P.ExistsChartForParameterFiber_M88256
import P.CoordinatePowerConditionHolds_M71874
import P.DegreeEqOfMemHomogeneousSupport_M39746

namespace ArithmeticAnalysis

open MvPolynomial NumberFieldEmbeddings_1

open private iterated_cube_growth_bound degree_eq_of_mem_homogeneous_support_1 coeff_aeval_sum_monomials from P.DegreeEqOfMemHomogeneousSupport_M39746

section

variable {σ : Type} (O : Subring ℂ)

def analytic_power_series_subring (σ : Type) : Subring (MvPowerSeries σ ℂ) where
  carrier := {a | ∀ d, MvPowerSeries.coeff d a ∈ O}
  mul_mem' := fun ha hb d => by
    classical
    rw [MvPowerSeries.coeff_mul]
    exact sum_mem fun p _ => mul_mem (ha p.1) (hb p.2)
  one_mem' := fun d => by
    classical
    rw [MvPowerSeries.coeff_one]
    split_ifs
    exacts [one_mem _, zero_mem _]
  add_mem' := fun ha hb d => by
    rw [map_add]
    exact add_mem (ha d) (hb d)
  zero_mem' := fun d => by
    rw [map_zero]
    exact zero_mem _
  neg_mem' := fun ha d => by
    rw [map_neg]
    exact neg_mem (ha d)

variable [Fintype σ] (H : Set (σ → ℂ))

def analytic_function_subring_1 : Subring ((σ → ℂ) → ℂ) where
  carrier := {F | ∃ a ∈ analytic_power_series_subring O σ, has_fourier_expansion_2 H a F}
  mul_mem' := fun ⟨a, ha, h⟩ ⟨b, hb, k⟩ => ⟨a * b, mul_mem ha hb, h.mul k⟩
  one_mem' := ⟨MvPowerSeries.C 1, by rw [map_one]; exact one_mem _, has_fourier_expansion_2.const 1⟩
  add_mem' := fun ⟨a, ha, h⟩ ⟨b, hb, k⟩ => ⟨a + b, add_mem ha hb, h.add k⟩
  zero_mem' := ⟨MvPowerSeries.C 0, by rw [map_zero]; exact zero_mem _, has_fourier_expansion_2.const 0⟩
  neg_mem' := fun ⟨a, ha, h⟩ => ⟨-a, neg_mem ha, fun ξ hξ => by simpa using (h ξ hξ).neg⟩

variable {O H}

theorem ana_104 {F G : (σ → ℂ) → ℂ} (h : F ∈ analytic_function_subring_1 O H) (e : ∀ ξ ∈ H, F ξ = G ξ) :
    G ∈ analytic_function_subring_1 O H := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, fun ξ hξ => e ξ hξ ▸ h ξ hξ⟩

theorem con_108 {z : ℂ} (hz : z ∈ O) : (fun _ => z) ∈ analytic_function_subring_1 O H := by
  classical
  refine ⟨MvPowerSeries.C z, fun d => ?_, has_fourier_expansion_2.const z⟩
  rw [MvPowerSeries.coeff_C]
  split_ifs
  exacts [hz, zero_mem _]

end

theorem lin_106 (O : Subring ℂ) {ρ υ : Type} (s : Finset υ) {b : ℕ} (hb : 0 < b) {A : ρ → υ → ℂ}
    (hA : ∀ r, ∀ u ∈ s, ele_100 b (A r u)) (hO : ∀ r u, A r u ∈ O) {q : υ → ℂ}
    (hq : ∀ r, ∑ u ∈ s, A r u * q u = 0) {o : υ} (ho : o ∈ s) (eva_108 : q o ≠ 0) :
    ∃ c : υ → ℂ, (∀ r, ∑ u ∈ s, A r u * c u = 0) ∧ c o ≠ 0 ∧
      (∀ u, ele_100 ((2 * b * (s.card + 1)) ^ 3 ^ s.card) (c u)) ∧ ∀ u, c u ∈ O := by
  classical
  induction hn : s.card generalizing s b A with
  | zero => simp [Finset.card_eq_zero.1 hn] at ho
  | succ n ih =>
    by_cases hp : ∀ r, ∀ u ∈ s, u ≠ o → A r u = 0
    · refine ⟨fun u => if u = o then 1 else 0, fun r => ?_, by simp, fun u => ?_, fun u => ?_⟩
      · have h := hq r
        rw [Finset.sum_eq_single_of_mem o ho fun u hu k => by rw [hp r u hu k, zero_mul]] at h ⊢
        rw [(mul_eq_zero.1 h).resolve_right eva_108, zero_mul]
      · beta_reduce
        split_ifs
        exacts [(ele_100.degree_one_of_finite_order IsOfFinOrder.one).mono (Nat.one_le_pow _ _ (by positivity)), .exists_bounded_local_ideal_expansion]
      · beta_reduce
        split_ifs
        exacts [one_mem _, zero_mem _]
    push Not at hp
    obtain ⟨r₀, u₀, h_mem_1062, polynomial_bound_of_arithmetic_point, hp⟩ := hp
    have hc : (s.erase u₀).card = n := by rw [Finset.card_erase_of_mem h_mem_1062, hn, Nat.add_sub_cancel]
    have key (x : υ → ℂ) (r) : ∑ u ∈ s.erase u₀, (A r₀ u₀ * A r u + -(A r u₀ * A r₀ u)) * x u =
        A r₀ u₀ * ∑ u ∈ s.erase u₀, A r u * x u - A r u₀ * ∑ u ∈ s.erase u₀, A r₀ u * x u := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := ih (s.erase u₀) (b := b * b + b * b) (by positivity)
      (A := fun r u => A r₀ u₀ * A r u + -(A r u₀ * A r₀ u))
      (fun r u hu => ((hA r₀ u₀ h_mem_1062).mul (hA r u (Finset.mem_of_mem_erase hu))).add
        ((hA r u₀ h_mem_1062).mul (hA r₀ u (Finset.mem_of_mem_erase hu))).exi_106)
      (fun r u => add_mem (mul_mem (hO _ _) (hO _ _)) (neg_mem (mul_mem (hO _ _) (hO _ _))))
      (fun r => by
        have h₁ := hq r
        have h₂ := hq r₀
        rw [← Finset.add_sum_erase _ _ h_mem_1062] at h₁ h₂
        rw [key]
        linear_combination A r₀ u₀ * h₁ - A r u₀ * h₂)
      (Finset.mem_erase.2 ⟨polynomial_bound_of_arithmetic_point.symm, ho⟩) hc
    refine ⟨fun u => if u = u₀ then -∑ v ∈ s.erase u₀, A r₀ v * c v else A r₀ u₀ * c u, fun r => ?_,
      by simp [polynomial_bound_of_arithmetic_point.symm, hp, hc₂], fun u => ?_, fun u => ?_⟩
    · have h := hc₁ r
      rw [key, Finset.mul_sum] at h
      rw [← Finset.add_sum_erase _ _ h_mem_1062, ← h, sub_eq_neg_add]
      refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun u hu => ?_)
      simp only [Finset.ne_of_mem_erase hu, ite_false, mul_left_comm]
    · refine ele_100.mono ?_ (iterated_cube_growth_bound b n)
      beta_reduce
      split_ifs
      · refine (ele_100.pol_100 fun v wed_100 => (hA r₀ v (Finset.mem_of_mem_erase wed_100)).mul (hc₃ v)).exi_106.mono ?_
        rw [hc]
        exact Nat.mul_le_mul_right _ n.le_succ
      · exact ((hA r₀ u₀ h_mem_1062).mul (hc₃ u)).mono (Nat.le_mul_of_pos_left _ n.succ_pos)
    · beta_reduce
      split_ifs
      exacts [neg_mem (sum_mem fun v _ => mul_mem (hO _ _) (hc₄ v)), mul_mem (hO _ _) (hc₄ u)]

variable {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B)

theorem System.pla_100 {O : Subring ℂ} (eva_108 : X.con_100.Nonempty) {s : S} {i : ι}
    (h : (fun ξ => X.value s ξ i) ∈ analytic_function_subring_1 O X.domain) : X.specializes_to_endomorphism_polynomial s i ∈ analytic_power_series_subring O σ := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨-, -, ξ, hξ, -⟩ := eva_108
  have e : X.specializes_to_endomorphism_polynomial s i - a = 0 := has_fourier_expansion_2.integral_frame_root_estimate
    (fun η hη => by simpa only [map_sub, sub_mul, sub_self] using (X.endomorphism_polynomial_evaluation s i η hη).sub (h η hη)) X.isOpen
    ⟨ξ, hξ⟩ fun η hη t => X.sub_add_mem_lattice_of_weierstrass_eq η hη t (by simp)
  rwa [sub_eq_zero.1 e]

theorem System.hom_101 {τ : Type} [Fintype τ] {O : Subring ℂ}
    (hO : ∀ s i, (fun ξ => X.value s ξ i) ∈ analytic_function_subring_1 O X.domain) (eva_108 : X.con_100.Nonempty) (y : τ → ι)
    (hτ : Fintype.card τ ≤ B + 1) {P : MvPolynomial τ ℂ} (hP : P.IsHomogeneous (polynomial_size_majorant B))
    (h : ∀ p ∈ X.con_100, eval (fun o => p (y o)) P = 0) {e : τ →₀ ℕ} (he : P.coeff e ≠ 0) :
    ∃ Q : MvPolynomial τ ℂ, Q.IsHomogeneous (polynomial_size_majorant B) ∧ Q.coeff e ≠ 0 ∧
      ele_100 (cone_polynomial_height_bound B) (Q.coeff e) ∧ (∀ d, Q.coeff d ∈ O) ∧
        ∀ p ∈ X.con_100, eval (fun o => p (y o)) Q = 0 := by
  classical
  obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := lin_106 O
    (ρ := S × {d : σ →₀ ℕ // d.degree ≤ B ^ 2 * polynomial_size_majorant B})
    P.support (b := (B ^ 2 * polynomial_size_majorant B + 2) ^ (2 * B * polynomial_size_majorant B)) (by positivity)
    (A := fun r u => MvPowerSeries.coeff r.2.1 (aeval (X.specializes_to_endomorphism_polynomial r.1 ∘ y) (monomial u (1 : ℂ))))
    (fun r u hu => (pow_101 (fun o => X.power_series_coeff_bound r.1 (y o)) u r.2.1).mono (by
      rw [degree_eq_of_mem_homogeneous_support_1 hP hu]
      refine (Nat.pow_le_pow_left (Nat.add_le_add_right r.2.2 2) _).trans (Nat.pow_le_pow_right (by omega) ?_)
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (by have := X.card_sym_square_le; omega)))
    (fun r u => by
      have k : aeval (X.specializes_to_endomorphism_polynomial r.1 ∘ y) (monomial u (1 : ℂ)) ∈ analytic_power_series_subring O σ := by
        rw [aeval_monomial, map_one, one_mul]
        exact prod_mem fun o _ => pow_mem (X.pla_100 eva_108 (hO r.1 (y o))) _
      exact k _)
    (q := P.coeff) (fun r => by
      rw [← coeff_aeval_sum_monomials, ← P.as_sum, ← aeval_rename,
        X.polynomial_window_estimate eva_108 fun p hp => (eval_rename y p P).trans (h p hp), map_zero])
    (mem_support_iff.2 he) he
  have hQ : (∑ u ∈ P.support, monomial u (c u)).IsHomogeneous (polynomial_size_majorant B) :=
    .sum _ _ _ fun u hu => isHomogeneous_monomial _ (degree_eq_of_mem_homogeneous_support_1 hP hu)
  have co_mul_vec_eq_map_of_real_mul_vec (d) : (∑ u ∈ P.support, monomial u (c u)).coeff d = if d ∈ P.support then c d else 0 := by
    simp [coeff_monomial]
  refine ⟨_, hQ, by rwa [co_mul_vec_eq_map_of_real_mul_vec, ite_eq_left (mem_support_iff.2 he)], ?_, fun d => ?_, fun p hp => ?_⟩
  · rw [co_mul_vec_eq_map_of_real_mul_vec, ite_eq_left (mem_support_iff.2 he)]
    have hl := card_support_le_of_homogeneous hτ hP
    refine (hc₃ e).mono ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ hl)) _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) hl)))
  · rw [co_mul_vec_eq_map_of_real_mul_vec]
    split_ifs
    exacts [hc₄ d, zero_mem _]
  · refine (eval_rename y p _).symm.trans (X.hom_103 hQ.rename_isHomogeneous (fun s d hd => ?_) p hp)
    rw [aeval_rename, coeff_aeval_sum_monomials]
    exact hc₁ (s, ⟨d, hd⟩)

theorem System.cyc_100 {κ : Type} [Fintype κ] {ζ : ℂ} {n : ℕ} (hn : n ≠ 0) (hζ : ζ ^ n = 1)
    (hO : ∀ s i, (fun ξ => X.value s ξ i) ∈ analytic_function_subring_1 (Algebra.adjoin ℤ {ζ}).toSubring X.domain)
    {y : κ → ι} {f : ι} {l : κ} (hκ : Fintype.card κ ≤ B) (hy : X.admissible_index_map y)
    (hl : X.Dominates_1 y (y l)) (eva_108 : ∃ p ∈ X.con_100, p (y l) ≠ 0) {C : ℝ}
    (bound : ∀ s, ∀ ξ ∈ X.reduced, ‖X.value s ξ f‖ ≤ C * ‖X.value s ξ ∘ y‖) :
    coordinate_approximation_bound (cone_polynomial_height_bound B ^ n) (polynomial_size_majorant B * n) X.con_100 (fun p => p ∘ y) fun p => p f := by
  obtain ⟨p₀, hp₀, h₀⟩ := eva_108
  have ana_103 (s : S) : AnalyticOnNhd ℂ (X.value s) X.domain := fun ξ hξ =>
    analyticAt_pi_iff.2 fun i => (X.endomorphism_polynomial_evaluation s i).analytic_on_nhd_value X.isOpen ξ hξ
  obtain ⟨G, h₁, h₂, h₃⟩ := cone_estimate_of_smul_closed (τ := Option σ) (E := ℂ × (σ → ℂ))
    (T := X.add_102 y f) (by simp [add_comm]) (r := polynomial_size_majorant B) (C := C) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.exists_analytic_parametrization ana_103 hy hl) (o := some l) ⟨_, ⟨p₀, hp₀, rfl⟩, h₀⟩
    (System.mem_pairing_cone_of_ne_zero ana_103 (some l) hl) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, -, rfl⟩, rfl⟩
      obtain ⟨s', coordinate_values, h_loc_11991, d, -, e⟩ := X.reduce s ξ hξ
      rw [e, smul_smul]
      change ‖(c * d) • X.value s' coordinate_values f‖ ≤ C * ‖(c * d) • (X.value s' coordinate_values ∘ y)‖
      rw [norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bound s' coordinate_values h_loc_11991) (norm_nonneg _))
    (System.eva_109 ana_103) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := coordinate_power_condition_holds σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  obtain ⟨Q, k₁, k₂, k₃, k₄, hle_110⟩ := X.hom_101 hO ⟨p₀, hp₀⟩ (fun o : Option κ => o.elim f y)
    (by simpa using hκ) (P := G) h₁ (fun p hp => h₃ _ ⟨p, hp, rfl⟩) (e := Finsupp.single none (polynomial_size_majorant B)) h₂
  refine coordinate_approximation_bound.vanishing_of_algebraic_coeffs hn hζ k₁ k₂ k₃ k₄ fun p hp => ?_
  refine Eq.trans (congrArg (fun x => MvPolynomial.eval x Q) (funext fun o => ?_)) (hle_110 p hp)
  cases o <;> rfl

end ArithmeticAnalysis
