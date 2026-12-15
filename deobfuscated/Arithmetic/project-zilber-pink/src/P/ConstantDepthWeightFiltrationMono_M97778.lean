module
public import P.RelationCoeffWeightFiltration_M56690
public import Q.ArithmeticAction_M31110

@[expose] public section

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

theorem constant_mem_weight_filtration {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (r : K) : (C r : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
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
  rw [show (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff j = MvPolynomial.X (⟨(l, j), hjn⟩ : RelationTerm fun _ : ι => n) by simp [exists_universal_support_polynomial, hjn]; rfl]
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
    (hm : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ} {x : σ → WittVector p S} {γ : ℤ}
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
        weight_filtration_1 p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hrel j le_rfl
    have e : (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
