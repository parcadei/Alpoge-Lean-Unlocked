import P.ExistsUniformGrowthExponent_M67765
import Q.ArithmeticAction_M54411
import Q.ArithmeticAction_M31110

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open MultivariatePolynomial_2 w_arith.exists_symplectic_action_with_shift.Core

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem coeff_sub_of_initial_zero {n : ℕ} (a x : WittVector p S) (hx : MultivariateRelations_1.Z n x) {j : ℕ}
    (hj : j < n) :
    (a - x).coeff j = a.coeff j := by
  have ht : WittVector.truncate n (a - x) = WittVector.truncate n a := by
    have h0 : WittVector.truncate n x = 0 := by
      ext i
      rw [WittVector.coeff_truncate, hx i i.2, TruncatedWittVector.coeff_zero]
    rw [map_sub, h0, sub_zero]
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) ht
  simpa only [WittVector.coeff_truncate] using this

theorem initial_zero_pow [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0) (k : ℕ) :
    MultivariateRelations_1.Z k (E ^ k) := by
  induction k with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    rw [pow_succ]
    exact MultivariateRelations_1.Z.mul ih fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hE

private theorem witt_shift_eq_sub_pow (n : ℕ) (D : WittVector p S) :
    D * witt_vector_shift n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have hinv : witt_vector_shift n D = ∑ k ∈ Finset.range n,
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
      WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) := by
    unfold witt_vector_shift
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
    ring
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0)))
      (WittVector.teichmuller p (D.coeff 0)) n
  rw [hinv]
  generalize WittVector.teichmuller p (D.coeff 0) = T at h ⊢
  generalize ∑ k ∈ Finset.range n, (-(D - T)) ^ k * T ^ (n - 1 - k) = s at h ⊢
  generalize hE : D - T = E at h ⊢
  linear_combination (-1 : WittVector p S) * h + s * hE

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition

open w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition in
theorem w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.prime_ring_indicator : w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.witt_shift_product_teichmuller_condition := by
  intro p _ S _ _ n D j hj
  rw [witt_shift_eq_sub_pow, neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
  refine coeff_sub_of_initial_zero _ _ ?_ hj
  have hE : (D - WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0 := by
    change WittVector.constantCoeff (D - WittVector.teichmuller p (D.coeff 0)) = 0
    rw [map_sub]
    change D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self]
  simpa using MultivariatePolynomial_2.MultivariateRelations_1.Z.mul (i := 0) (fun i hi => absurd hi (Nat.not_lt_zero i))
      (initial_zero_pow hE n)

end

end

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.exists_symplectic_action_with_shift.Core

def analytic_coordinate_filtration (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (ω : ι → ℝ) (u : ℝ) :
    MultivariatePolynomial_2.Mri_100 (AnalyticCoordinateData K n ι) where
  F x := (weight_filtration_1 p _ K ω (x * u)).toAddSubgroup
  one := by
    show (1 : AnalyticCoordinateData K n ι) ∈ weight_filtration_1 p _ K ω (((0 : ℤ) : ℝ) * u)
    simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p (fun _ : ι => n) K ω 0)) 0
  mul := fun {x y a b} ha hb => by
    show a * b ∈ weight_filtration_1 p _ K ω (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mul_mem_weight_filtration_add_2 ha hb

theorem witt_coefficient_shift {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ} (n : ℕ)
    {D : WittVector p S} (hD : MultivariatePolynomial_2.witt_coefficient_condition Φ 1 m D) : MultivariatePolynomial_2.witt_coefficient_condition Φ ((n : ℤ) - 1) m (witt_vector_shift n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : MultivariatePolynomial_2.witt_coefficient_condition Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := MultivariatePolynomial_2.witt_coefficient_condition.witt_weight_bound_teichmuller h0
  have hs : MultivariatePolynomial_2.witt_coefficient_condition Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hD.add ht.exi_106
  have hneg : MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (-1 : WittVector p S) := (MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer (Φ := Φ) (m := m)).exi_106
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).ideal_morphism_transport (by omega)

theorem monomial_relation_condition_holds : monomial_relation_condition := by
  intro p _ K _ _ n ι ω γ D hD j hj
  have hn : 1 ≤ n := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have key : ∀ (x : ℤ) (i : ℕ), ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
    intro x i
    have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpn, pow_succ, mul_div_mul_right _ _ hp.ne']
    push_cast
    ring
  have h_loc_11879 : MultivariatePolynomial_2.witt_coefficient_condition (analytic_coordinate_filtration p K n ω (γ / (p : ℝ) ^ (n - 1))) 1 (n - 1) D := fun i hi => by
    show D.coeff i ∈ weight_filtration_1 p _ K ω (((1 * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)))
    rw [key 1 i, Int.cast_one, one_mul]
    exact hD i (by omega)
  have hI := witt_coefficient_shift n h_loc_11879
  have hc : ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      ((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    rw [key _ j, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  refine ⟨?_, ?_⟩
  · have h := hI j (by omega)
    change (witt_vector_shift n D).coeff j ∈
      weight_filtration_1 p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h
  · have h := hI.exi_106 j (by omega)
    change (-witt_vector_shift n D).coeff j ∈
      weight_filtration_1 p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.exists_symplectic_action_with_shift.Core

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

theorem constant_depth_weight_filtration_mono_1 {ι : Type} (ω : ι → ℝ) {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_filtration_1 p (fun _ : ι => n) K ω γ ≤ weight_filtration_1 p (fun _ : ι => n) K ω γ' := by
  intro P hP
  exact mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hP a ha).trans h

theorem constant_mem_weight_filtration {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (r : K) :
    (C r : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  classical
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_C] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (if_neg (Ne.symm h))
  subst h0
  simp [finrank_adjoin_le_card_of_galois_labels]

def coordinate_complexity_filtration_1 {ι : Type} (τ : ι → ℝ) (u : ℝ) : MultivariatePolynomial_2.Mri_100 (AnalyticCoordinateData K n ι) where
  F x := (weight_filtration_1 p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : AnalyticCoordinateData K n ι) ∈ weight_filtration_1 p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact constant_mem_weight_filtration p K τ 1
  mul := fun {x y a b} ha hb => by
    show a * b ∈ weight_filtration_1 p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mul_mem_weight_filtration_add_2 ha hb

theorem monotone_coordinate_filtration {ι : Type} (τ : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (coordinate_complexity_filtration_1 p K n τ u).F := by
  intro x y hxy P hP
  exact constant_depth_weight_filtration_mono_1 p K n τ (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hP

theorem algebra_map_mem_coordinate_filtration_zero_1 {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (AnalyticCoordinateData K n ι) r ∈ (coordinate_complexity_filtration_1 p K n τ u).F 0 := by
  show algebraMap K (AnalyticCoordinateData K n ι) r ∈ weight_filtration_1 p _ K τ (((0 : ℤ) : ℝ) * u)
  rw [Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact constant_mem_weight_filtration p K τ r

theorem universal_polynomial_support_bound {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀) (l : ι)
    {m : ℕ} (hm : m < n) :
    MultivariatePolynomial_2.witt_coefficient_condition (coordinate_complexity_filtration_1 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m (exists_universal_support_polynomial p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := lt_of_le_of_lt hj hm
  show (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff j ∈
    weight_filtration_1 p _ K τ ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n))
  rw [show (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff j =
      MvPolynomial.X (⟨(l, j), hjn⟩ : RelationTerm fun _ : ι => n) by simp [exists_universal_support_polynomial, hjn]; rfl]
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  classical
  have hs : a ∈ ({Finsupp.single (⟨(l, j), hjn⟩ : RelationTerm fun _ : ι => n) 1} : Finset _) := by
    rw [← MvPolynomial.support_X (R := K)]
    exact ha
  have h0 : a = Finsupp.single (⟨(l, j), hjn⟩ : RelationTerm fun _ : ι => n) 1 := Finset.mem_singleton.1 hs
  subst h0
  show Finsupp.weight (fun v : RelationTerm fun _ : ι => n => τ v.1.1 * exists_monic_division_degree_bound p v)
    (Finsupp.single (⟨(l, j), hjn⟩ : RelationTerm fun _ : ι => n) 1) ≤ _
  refine (Finsupp.weight_single ..).trans_le ?_
  show (1 : ℕ) • (τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ≤ _
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  rw [one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) hp
    _ = (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring

theorem witt_coefficient_condition_of_family {σ S : Type} [CommRing S] [Algebra K S] {Φ : MultivariatePolynomial_2.Mri_100 S}
    (hm : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ}
    {x : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hx : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (x i)) {P : MvPolynomial σ (WittVector p K)} {e : ℕ}
    (hP : P.totalDegree ≤ e) :
    MultivariatePolynomial_2.witt_coefficient_condition Φ (e * γ) m (eval₂Hom (WittVector.map (algebraMap K S)) x P) := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun a ha => ?_
  have height_bound_prod : ∀ s : Finset σ, MultivariatePolynomial_2.witt_coefficient_condition Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, x i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hx i).pow (a i)).mul ih).ideal_morphism_transport (by push_cast; ring)
  refine ((MultivariatePolynomial_2.witt_coefficient_condition.algebraic_relation_of_cofinite_specializations hK (P.coeff a)).mul (height_bound_prod a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

end

theorem polynomial_size_majorant : relation_coeff_weight_filtration := by
  intro p _ K _ _ n α β den num c τ t₀ hden hnum ht₀ hτ j hj
  have hu : 0 ≤ t₀ * p / (p : ℝ) ^ n := by positivity
  have hm := monotone_coordinate_filtration p K n (ι := α ⊕ β) τ hu
  have hK := algebra_map_mem_coordinate_filtration_zero_1 p K n (ι := α ⊕ β) τ (t₀ * p / (p : ℝ) ^ n)
  have huni : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (coordinate_complexity_filtration_1 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K l) :=
    fun l => universal_polynomial_support_bound p K n (fun l => (hτ l).2) l hj
  have hD : MultivariatePolynomial_2.witt_coefficient_condition (coordinate_complexity_filtration_1 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (coordinate_witt_vector p K n (β := β) den) :=
    witt_coefficient_condition_of_family p K hm hK zero_le_one (fun a => huni (.inl a)) hden
  have hW : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (coordinate_complexity_filtration_1 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a)) (num l)) :=
    fun l => witt_coefficient_condition_of_family p K hm hK zero_le_one (fun a => huni (.inl a)) (hnum l)
  refine ⟨?_, fun l => ?_⟩
  · have h : (coordinate_witt_vector p K n (β := β) den).coeff j ∈
        weight_filtration_1 p _ K τ ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hD j le_rfl
    have e : ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h
  · have hrel : MultivariatePolynomial_2.witt_coefficient_condition (coordinate_complexity_filtration_1 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
        (rel p K n den num l) := by
      show MultivariatePolynomial_2.witt_coefficient_condition _ _ j (witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a)) den *
        exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inr l) -
        witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a)) (num l))
      rw [sub_eq_add_neg]
      exact MultivariatePolynomial_2.witt_coefficient_condition.add ((hD.mul (huni (.inr l))).ideal_morphism_transport (by ring)) ((hW l).exi_106.mono hm (by omega))
    have h : (rel p K n den num l).coeff j ∈
        weight_filtration_1 p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) :=
                hrel j le_rfl
    have e : (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition

end

end
