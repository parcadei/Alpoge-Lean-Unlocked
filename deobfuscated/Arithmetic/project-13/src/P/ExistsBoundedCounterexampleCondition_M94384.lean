import P.Count_M25012
import Q.ArithmeticAction_M54411

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
open MultivariatePolynomial_2

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : Mri_100 S} {α m : ℕ} {γ δ : ℤ}
  {a b : WittVector p S}

omit [Fact p.Prime] in
theorem filtered_witt_bound.witt_coefficient_of_filtered_bound (hΦ : Monotone Φ.F) (ha : filtered_witt_bound p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    witt_coefficient_condition Φ (γ + α * j) j a := fun i hi =>
  hΦ (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)) (ha i (hi.trans hj))

omit [Fact p.Prime] in
theorem filtered_witt_bound.mono (hΦ : Monotone Φ.F) (ha : filtered_witt_bound p Φ α γ m a) (h : γ ≤ δ) :
    filtered_witt_bound p Φ α δ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem filtered_witt_bound.exists_bounded_local_ideal_expansion : filtered_witt_bound p Φ α γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem filtered_witt_bound.add (hΦ : Monotone Φ.F) (ha : filtered_witt_bound p Φ α γ m a) (hb : filtered_witt_bound p Φ α γ m b) :
    filtered_witt_bound p Φ α γ m (a + b) :=
  fun j hj => (witt_coefficient_condition.add (ha.witt_coefficient_of_filtered_bound hΦ hj) (hb.witt_coefficient_of_filtered_bound hΦ hj)) j le_rfl

theorem filtered_witt_bound.exi_106 (hΦ : Monotone Φ.F) (ha : filtered_witt_bound p Φ α γ m a) : filtered_witt_bound p Φ α γ m (-a) :=
  fun j hj => (witt_coefficient_condition.exi_106 (ha.witt_coefficient_of_filtered_bound hΦ hj)) j le_rfl

theorem filtered_witt_bound.pol_100 (hΦ : Monotone Φ.F) {ι : Type} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, filtered_witt_bound p Φ α γ m (c i)) : filtered_witt_bound p Φ α γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact filtered_witt_bound.exists_bounded_local_ideal_expansion
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hΦ
        (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

omit [Fact p.Prime] in
theorem filtered_witt_bound.filtered_witt_bound_of_monotone (hΦ : Monotone Φ.F) (ha : witt_coefficient_condition Φ γ m a) : filtered_witt_bound p Φ α γ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity))
    (ha j hj)

omit [Fact p.Prime] in
theorem filtered_witt_bound.filtered_witt_bound_of_constant_zero (hΦ : Monotone Φ.F) (ha : witt_coefficient_condition Φ γ m a) (h0 : a.coeff 0 = 0) :
    filtered_witt_bound p Φ α (γ - α) m a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h0]
    exact zero_mem _
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha j hj)
    have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]

theorem filtered_witt_bound.filtered_prime_power_condition {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + α * i) * (p : ℤ) ^ i)) :
    filtered_witt_bound p Φ α γ m (MultivariateRelations_1.filtered_prime_power_condition p i x) := by
  intro j _
  rw [MultivariateRelations_1.filtered_prime_power_coeff]
  split_ifs with h
  · subst h
    exact hx
  · exact zero_mem _

theorem filtered_witt_bound.congr (ha : filtered_witt_bound p Φ α γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : filtered_witt_bound p Φ α γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]
  exact ha j hj

theorem filtered_witt_bound.mul [CharP S p] (hΦ : Monotone Φ.F) (ha : filtered_witt_bound p Φ α γ m a)
    (hb : filtered_witt_bound p Φ α δ m b) :
    filtered_witt_bound p Φ α (γ + δ) m (a * b) := by
  refine filtered_witt_bound.congr (a := (∑ i ∈ Finset.range (m + 1), MultivariateRelations_1.filtered_prime_power_condition p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), MultivariateRelations_1.filtered_prime_power_condition p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine filtered_witt_bound.pol_100 hΦ fun i hi => filtered_witt_bound.pol_100 hΦ fun l hl => ?_
    rw [MultivariateRelations_1.filtered_prime_power_mul]
    apply filtered_witt_bound.filtered_prime_power_condition
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := Φ.pow (ha i hi') (p ^ l)
    have h2 := Φ.pow (hb l hl') (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← MultivariateRelations_1.truncate_eq_truncate_sum, ← MultivariateRelations_1.truncate_eq_truncate_sum]

def witt_complexity_subgroup (hΦ : Monotone Φ.F) (α : ℕ) (γ : ℤ) (m : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {a | filtered_witt_bound p Φ α γ m a}
  add_mem' ha hb := filtered_witt_bound.add hΦ ha hb
  zero_mem' := filtered_witt_bound.exists_bounded_local_ideal_expansion
  neg_mem' ha := filtered_witt_bound.exi_106 hΦ ha

def witt_complexity_filtration_2 [CharP S p] (hΦ : Monotone Φ.F) (α m : ℕ) : Mri_100 (WittVector p S) where
  F γ := witt_complexity_subgroup hΦ α γ m
  one := by
    show filtered_witt_bound p Φ α 0 m 1
    exact filtered_witt_bound.filtered_witt_bound_of_monotone hΦ witt_coefficient_condition.tendsto_of_flat_valuation_transfer
  mul {x y u v} hu wed_100 := by
    show filtered_witt_bound p Φ α (x + y) m (u * v)
    exact filtered_witt_bound.mul hΦ hu wed_100

theorem witt_add_coeff_sub_eq_truncated (j : ℕ) (a b : WittVector p S) :
    (a + b).coeff j - a.coeff j - b.coeff j
      = (WittVector.select (· < j) a + WittVector.select (· < j) b).coeff j := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have complexity_select_option : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l
    simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  set a2 := WittVector.select (fun i => ¬P i) a
  set blm_100 := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl
    rw [complexity_select_option]
    simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + blm_100)) := by
    have complex_linear_part_basis : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have antilinear_part_eq : WittVector.select P b + blm_100 = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -complex_linear_part_basis - antilinear_part_eq
  have hab := OrderedFamilyIso.witt_coeff_add_of_lower_zero (hi a) (hi b)
  have hcab := OrderedFamilyIso.witt_coeff_add_of_lower_zero (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [complexity_select_option]
    simp only [P, lt_irrefl, ↓reduceIte]
    have h1 : c2.coeff j = c.coeff j := by rw [complexity_select_option]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [complexity_select_option]; simp [P]
    have h3 : blm_100.coeff j = b.coeff j := by rw [complexity_select_option]; simp [P]
    rw [h1, h2, h3]
    ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left
      rw [complexity_select_option]
      simp [P, hl]

omit [Fact p.Prime] in
theorem filtered_witt_bound.witt_coefficient_select_lt (hΦ : Monotone Φ.F) (ha : filtered_witt_bound p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    witt_coefficient_condition Φ (γ - α + α * j) j (WittVector.select (· < j) a) := by
  intro l hl
  have complexity_select_option : (WittVector.select (· < j) a).coeff l = if l < j then a.coeff l else 0 := by
    simp [WittVector.select]
  rw [complexity_select_option]
  split_ifs with h
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha l (hl.trans hj))
    have h1 : (l : ℤ) + 1 ≤ j := by exact_mod_cast h
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]
  · exact zero_mem _

theorem filtered_witt_bound.witt_add_error_mem_filtration (hΦ : Monotone Φ.F) (ha : filtered_witt_bound p Φ α γ m a)
    (hb : filtered_witt_bound p Φ α γ m b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j - b.coeff j ∈ Φ.F
        ((γ - α + α * j) * (p : ℤ) ^ j) := by
  rw [witt_add_coeff_sub_eq_truncated]
  exact (witt_coefficient_condition.add (ha.witt_coefficient_select_lt hΦ hj) (hb.witt_coefficient_select_lt hΦ hj)) j le_rfl

theorem filtered_witt_bound.coeff_sum_sub_sum_coeff_mem (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι) (c : ι → WittVector p S)
    (h : ∀ i ∈ t, filtered_witt_bound p Φ α γ m (c i)) {j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ t, c i).coeff j - ∑ i ∈ t, (c i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, WittVector.zero_coeff, sub_self]
    exact zero_mem _
  | insert i t hi ih =>
    have hmem : ∀ l ∈ t, filtered_witt_bound p Φ α γ m (c l) := fun l hl => h l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have e : (c i + ∑ l ∈ t, c l).coeff j - ((c i).coeff j + ∑ l ∈ t, (c l).coeff j)
        = ((c i + ∑ l ∈ t, c l).coeff j - (c i).coeff j - (∑ l ∈ t, c l).coeff j)
          + ((∑ l ∈ t, c l).coeff j - ∑ l ∈ t, (c l).coeff j) := by ring
    rw [e]
    exact add_mem (filtered_witt_bound.witt_add_error_mem_filtration hΦ (h i (Finset.mem_insert_self _ _)) (filtered_witt_bound.pol_100 hΦ hmem) hj)
      (ih hmem)

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

theorem w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.witt_auxiliary_polynomial_law : ∀ (p : ℕ) [Fact p.Prime], w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.polynomial_relation_hypothesis p := by
  intro p _ S _ _ Φ α m hΦ
  refine ⟨⟨witt_complexity_filtration_2 hΦ α m, fun γ δ h a ha => filtered_witt_bound.mono hΦ ha h, fun γ a => Iff.rfl⟩,
    fun γ a ha => ⟨filtered_witt_bound.filtered_witt_bound_of_monotone hΦ ha, fun h0 => filtered_witt_bound.filtered_witt_bound_of_constant_zero hΦ ha h0⟩,
    fun γ ι t c hc j _ hjm => filtered_witt_bound.coeff_sum_sub_sum_coeff_mem hΦ t c hc hjm⟩

end

end

section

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

theorem truncated_witt_coeff {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

section Witt

variable (p : ℕ) {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]

variable {s : ℕ}

variable [Fact p.Prime] {H g : ℕ} {Φ : PolynomialGrowthFiltration K R s H} {y : R} {ξ : Fin s → R}

end Witt

end polynomial_degree_condition_3

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

end

end

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.analytic_image_condition_3
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

section Weight
variable {p : ℕ}

theorem wei_101 {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]

theorem finsupp_weight_mono {σ : Type} [Fintype σ] {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (b : σ →₀ ℕ) :
    Finsupp.weight w b ≤ Finsupp.weight w' b := by
  rw [wei_101, wei_101]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

theorem relation_coefficient_le_pole {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : block_coordinate_index p i v ≤ siegel_family_bound p v := by
  unfold block_coordinate_index siegel_family_bound
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

variable [Fact p.Prime]

theorem coeff_le_pole_weight {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) (v : Fin s × Fin m) :
    b v ≤ Finsupp.weight (siegel_family_bound p) b := by
  have wed_100 : 0 < siegel_family_bound p v := by
    unfold siegel_family_bound
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Fact.out : p.Prime).pos _)
  rw [wei_101]
  calc b v ≤ b v * siegel_family_bound p v := Nat.le_mul_of_pos_right _ wed_100
    _ ≤ ∑ u, b u * siegel_family_bound p u :=
      Finset.single_le_sum (f := fun u => b u * siegel_family_bound p u) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ v)

theorem finite_weight_le (s m N : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (siegel_family_bound p) b ≤ N}.Finite := by
  refine (Set.finite_range fun f : Fin s × Fin m → Fin (N + 1) =>
    Finsupp.equivFunOnFinite.symm fun v => (f v : ℕ)).subset fun b hb => ?_
  refine ⟨fun v => ⟨b v, Nat.lt_succ_of_le ((coeff_le_pole_weight b v).trans hb)⟩, ?_⟩
  ext v
  simp

end Weight

section Shell
variable (p : ℕ) [Fact p.Prime] {s m : ℕ} (l : ℕ)

end Shell

section Degree
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialGrowthFiltration K R s H)

end Degree

section Edge
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R]
  {s H : ℕ} (Φ : PolynomialGrowthFiltration K R s H)

end Edge

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R]
  {s H g m : ℕ} {Φ : PolynomialGrowthFiltration K R s H} {B : Type} [DecidableEq B] (𝒯 : FramePoleData p K Φ g B)
  (η : B → Fin m → GradedVanishingFiltration R s m) (N : ℕ)

end Frames

section polynomial_coordinate_space_1
variable {s m : ℕ}

variable (K : Type) [Field K]

end polynomial_coordinate_space_1

section Arithmetic

end Arithmetic

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.analytic_image_condition_3

end

end

section

namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

theorem finite_linear_image_bound {K U R ι : Type} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] [AddCommGroup R] [Module K R] [DecidableEq ι] (st : ι → ℕ)
    (f : ι → U →ₗ[K] R) (W : ι → Submodule K R) (hW : ∀ n, Module.Finite K (W n))
    (hf : ∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) (s : Finset ι) :
    (∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s) →
      Module.finrank K U ≤
        Module.finrank K ↥(⨅ n ∈ s, LinearMap.ker (f n)) + ∑ n ∈ s, Module.finrank K (W n) := by
  induction s using Finset.induction_on_max_value st with
  | empty =>
    intro _
    have htop : (⨅ n ∈ (∅ : Finset ι), LinearMap.ker (f n)) = ⊤ :=
      le_antisymm le_top (le_iInf fun n => le_iInf fun h => by simp at h)
    rw [htop, finrank_top]
    exact Nat.le_add_right _ _
  | insert a s ha hmax ih =>
    intro nonvanishing_on_closed_ball_of_frequently
    have h_loc_19099 : ∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s := by
      intro n hn n' hlt
      rcases Finset.mem_insert.mp (nonvanishing_on_closed_ball_of_frequently n (Finset.mem_insert_of_mem hn) n' hlt) with h | h
      · subst h; exact absurd (hmax n hn) (not_le.mpr hlt)
      · exact h
    have key := ih h_loc_19099
    have combine_arithmetic_bounds : ∀ u ∈ ⨅ n ∈ s, LinearMap.ker (f n), f a u ∈ W a := by
      intro u hu
      refine hf a u fun n' hlt => ?_
      rcases Finset.mem_insert.mp (nonvanishing_on_closed_ball_of_frequently a (Finset.mem_insert_self a s) n' hlt) with h | h
      · subst h; exact absurd hlt (lt_irrefl _)
      · simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
        exact hu n' h
    haveI := hW a
    let ψ := f a ∘ₗ (⨅ n ∈ s, LinearMap.ker (f n)).subtype
    have hrange : Module.finrank K (LinearMap.range ψ) ≤ Module.finrank K (W a) := by
      apply Submodule.finrank_mono
      rintro _ ⟨u, rfl⟩
      exact combine_arithmetic_bounds u u.2
    have exists_det_difference_representation : (LinearMap.ker ψ).map (⨅ n ∈ s, LinearMap.ker (f n)).subtype =
        ⨅ n ∈ insert a s, LinearMap.ker (f n) := by
      rw [LinearMap.ker_comp, Submodule.map_comap_subtype, Finset.iInf_insert]
      exact inf_comm _ _
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hk : Module.finrank K (LinearMap.ker ψ) =
        Module.finrank K ↥(⨅ n ∈ insert a s, LinearMap.ker (f n)) := by
      rw [← exists_det_difference_representation, Submodule.finrank_map_subtype_eq]
    rw [Finset.sum_insert ha]
    omega

theorem finite_submodule_condition_of_field : ∀ (K : Type) [Field K], polynomial_system_condition_53 K := by
  intro K _ U R ι _ _ _ _ _ _ st f W hW hf hlt
  classical
  have h := finite_linear_image_bound st f W hW hf Finset.univ
    (fun _ _ _ _ => Finset.mem_univ _)
  have hpos : 0 < Module.finrank K ↥(⨅ n ∈ (Finset.univ : Finset ι), LinearMap.ker (f n)) := by
    omega
  obtain ⟨⟨u, hu⟩, eva_108⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨u, fun h0 => eva_108 (Subtype.ext h0), fun n => ?_⟩
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
  exact hu n (Finset.mem_univ n)

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial

end
