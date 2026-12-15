import P.FinitePrimeHeight_M41134
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Universal
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (m : ℕ)

def indexed_witt_vector_over_mv_polynomial {N : ℕ} (b : Fin (N - 1)) :
    WittVector p (MvPolynomial (Fin (N - 1) × ℕ) (Pol_101 K fun _ : ι => m + 1)) :=
  WittVector.mk p fun k => X (b, k)

theorem eval_substitution_of_eq_on_vars {N : ℕ} (y : Fin (N - 1) → Fin N → ι) {S : Type} [CommRing S]
    (ψ : MvPolynomial (Fin (N - 1) × ℕ) (Pol_101 K fun _ : ι => m + 1) →+* S) (e : Pol_101 K (fun _ : ι => m +
        1) →+* S)
    (f : Fin (N - 1) × ℕ → S) (hX : ∀ v, ψ (X v) = f v) (hC : ∀ u, ψ (C u) = e u) (i : Fin N) :
    WittVector.map ψ (witt_coordinate_lift_of_rows p K (Fin (N - 1) × ℕ) m N y (indexed_witt_vector_over_mv_polynomial p K m) i) =
      ∑ b, WittVector.mk p (fun k => f (b, k)) * WittVector.map e (exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y
          b i)) := by
  simp only [witt_coordinate_lift_of_rows, map_sum, map_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  · ext k
    simp [indexed_witt_vector_over_mv_polynomial, WittVector.map_coeff, hX]
  · ext k
    simp [WittVector.map_coeff, hC]

theorem witt_row_eval_vanishing [Infinite K] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (Q : Pol_101 K fun _ : Fin N
    => m + 1)
    (coordinate_linear_map_2 : Submodule K (Pol_101 K fun _ : ι => m + 1))
    (hNN : ∀ a : Fin (N - 1) → WittVector p K, ev K (fun _ : Fin N => m + 1) (witt_coordinate_extension p K m N y a)
        Q ∈ coordinate_linear_map_2)
    (α : Fin (N - 1) × ℕ →₀ ℕ) :
    (ev K (fun _ : Fin N => m + 1) (witt_coordinate_lift_of_rows p K (Fin (N - 1) × ℕ) m N y (indexed_witt_vector_over_mv_polynomial p K m))
        Q).coeff α ∈ coordinate_linear_map_2 := by
  set G := ev K (fun _ : Fin N => m + 1) (witt_coordinate_lift_of_rows p K (Fin (N - 1) × ℕ) m N y (indexed_witt_vector_over_mv_polynomial p K
      m)) Q with hG
  have hspec : ∀ x : Fin (N - 1) × ℕ → K,
      aeval (R := Pol_101 K fun _ : ι => m + 1) (fun v => C (x v)) G =
        ev K (fun _ : Fin N => m + 1) (witt_coordinate_extension p K m N y fun b => WittVector.mk p fun k => x (b,
            k)) Q := by
    intro x
    have h := map_coordinate_eval (K := K)
      ((aeval (R := Pol_101 K fun _ : ι => m + 1) fun v => (C (x v) : Pol_101 K fun _ : ι => m +
          1)).restrictScalars K)
      (witt_coordinate_lift_of_rows p K (Fin (N - 1) × ℕ) m N y (indexed_witt_vector_over_mv_polynomial p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have exists_ad_nilpotent_eigenvector_of_row_pairings : WittCoordinateLift.map (((aeval (R := Pol_101 K fun _ : ι => m + 1) fun v => (C (x v) : Pol_101 K fun _ : ι =>
        m + 1)).restrictScalars
        K : MvPolynomial (Fin (N - 1) × ℕ) (Pol_101 K fun _ : ι => m + 1) →ₐ[K] Pol_101 K fun _ : ι => m + 1) :
          MvPolynomial (Fin (N - 1) × ℕ) (Pol_101 K fun _ : ι => m + 1) →+* Pol_101 K fun _ : ι => m + 1)
        (witt_coordinate_lift_of_rows p K (Fin (N - 1) × ℕ) m N y (indexed_witt_vector_over_mv_polynomial p K m)) =
          witt_coordinate_extension p K m N y fun b => WittVector.mk p fun k => x (b, k) := by
      funext i
      rw [WittCoordinateLift.map, eval_substitution_of_eq_on_vars p K m y _ (RingHom.id _) (fun v => C (x v)) (fun v =>
          by simp)
        (fun u => by simp)]
      simp only [witt_coordinate_extension]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1 <;> ext k <;> simp [WittVector.map_coeff]
    rw [hG, h, exists_ad_nilpotent_eigenvector_of_row_pairings]
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff coordinate_linear_map_2 (G.coeff α)).1 fun φ hφ => ?_
  rw [Submodule.mem_dualAnnihilator] at hφ
  set H : MvPolynomial (Fin (N - 1) × ℕ) K := ∑ d ∈ G.support, monomial d (φ (G.coeff d)) with hH
  have exi_115 : ∀ x, eval x H = φ (aeval (R := Pol_101 K fun _ : ι => m + 1) (fun v => C (x v)) G) := by
    intro x
    rw [hH, map_sum, aeval_def, eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have height_bound_prod : (∏ i ∈ d.support, (C (x i) : Pol_101 K fun _ : ι => m + 1) ^ d i) = C (∏ i ∈ d.support,
        x i ^ d i) := by
      simp [map_prod, map_pow]
    rw [eval_monomial, height_bound_prod, Algebra.algebraMap_self, RingHom.id_apply, mul_comm (G.coeff d), ←
        smul_eq_C_mul, map_smul,
      smul_eq_mul, mul_comm]
    rfl
  have h_ne_zero_173 : H = 0 := MvPolynomial.funext fun x => by
    rw [exi_115, hspec, map_zero, hφ _ (hNN _)]
  have hcoeff : H.coeff α = φ (G.coeff α) := by
    rw [hH, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, map_zero]
  rw [← hcoeff, h_ne_zero_173]
  simp

theorem witt_row_eval_support {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (Q : Pol_101 K fun _ : Fin N => m + 1) (γ :
    ℝ)
    (hQ : Q ∈ weight_filtration_1 p (fun _ : Fin N => m + 1) K 1 γ) (α : Fin (N - 1) × ℕ →₀ ℕ)
    (hα : α ∈ (ev K (fun _ : Fin N => m + 1) (witt_coordinate_lift_of_rows p K (Fin (N - 1) × ℕ) m N y (indexed_witt_vector_over_mv_polynomial p
        K m)) Q).support) :
    (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ) ≤ γ * (p : ℝ) ^ m := by
  have hz : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 (Pol_101 K fun _ : ι => m + 1) fun v : Fin (N - 1) × ℕ => ((p ^ v.2
      : ℕ) : ℤ)) 1 m
      (witt_coordinate_lift_of_rows p K (Fin (N - 1) × ℕ) m N y (indexed_witt_vector_over_mv_polynomial p K m) i) := by
    intro i
    unfold witt_coordinate_lift_of_rows
    refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun b _ => (MultivariatePolynomial_2.witt_coefficient_condition.mul (δ := 0) ?_ ?_).ideal_morphism_transport (add_zero 1)
    · intro j _
      simp only [indexed_witt_vector_over_mv_polynomial, WittVector.coeff_mk]
      convert MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := Pol_101 K fun _ : ι => m + 1)
        (fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) : ℤ)) (b, j) using 2
      push_cast
      ring
    · intro j _
      rw [WittVector.map_coeff, zero_mul]
      exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ _
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem := witt_eval_mem_filtration (Q := Q) (K := K) (dep := fun _ : Fin N => m + 1)
    (MultivariatePolynomial_2.weighted_polynomial_filtration_1 (Pol_101 K fun _ : ι => m + 1) fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) :
        ℤ)) (MultivariatePolynomial_2.monotone_weight_filtration _)
    (fun c => by rw [MvPolynomial.algebraMap_apply]; exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ _) (g := fun _ => 1)
    (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) (x := ⌊γ * (p : ℝ) ^ m⌋) (fun a ha => by
      have h := (mem_iff_support_weight_le.1 hQ) a ha
      rw [adjoint_weight_one_eq_sum] at h
      simp only [one_mul]
      rw [Int.le_floor]
      push_cast
      calc (∑ l, (exists_ring_maps_with_nilpotent_images p a l : ℝ))
          = (∑ l, (1 : Fin N → ℝ) l * ((exists_ring_maps_with_nilpotent_images p a l : ℝ) * p / (p : ℝ) ^ (m + 1))) * (p : ℝ) ^ m := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [Pi.one_apply, one_mul]
            field_simp
            ring
        _ ≤ γ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right h (by positivity))
  have h := (MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 hmem) α hα
  rw [MultivariatePolynomial_2.weight_int_cast] at h
  exact_mod_cast Int.le_floor.1 h
end Universal

section analytic_regularity_hypothesis_2
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ)

def scaled_weight_polynomial_filtration (σ : Type) : MultivariatePolynomial_2.Mri_100 (MvPolynomial σ (Pol_101 K fun _ : ι => m + 1)) where
  F x :=
    { carrier := {P | ∀ β, P.coeff β ∈ (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x}
      zero_mem' := fun β => by rw [MvPolynomial.coeff_zero]; exact zero_mem _
      add_mem' := fun hP hR β => by rw [MvPolynomial.coeff_add]; exact add_mem (hP β) (hR β)
      neg_mem' := fun hP β => by rw [MvPolynomial.coeff_neg]; exact neg_mem (hP β) }
  one := by
    classical
    show ∀ β, _
    intro β
    rw [coeff_one]
    split_ifs
    · exact (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
    · exact zero_mem _
  mul := by
    classical
    intro x y P R hP hR
    show ∀ β, _
    intro β
    rw [coeff_mul]
    exact sum_mem fun d _ => (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).mul (hP _) (hR _)

theorem monotone_polynomial_filtration (σ : Type) : Monotone (scaled_weight_polynomial_filtration p K ι m σ).F :=
  fun _ _ hxy _ hP β => MultivariatePolynomial_2.monotone_weight_filtration (R := K) _ hxy (hP β)

theorem monomial_weight_product {N : ℕ} (σ : Type) (c : ℕ)
    (f : Fin (N - 1) × ℕ → MvPolynomial σ (Pol_101 K fun _ : ι => m + 1))
    (hf : ∀ v, f v ∈ (scaled_weight_polynomial_filtration p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2)) (α : Fin (N - 1) × ℕ →₀
        ℕ) :
    (α.prod fun v e => f v ^ e) ∈
      (scaled_weight_polynomial_filtration p K ι m σ).F ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α
          : ℕ)) := by
  have hK : ∀ r : K, algebraMap K (MvPolynomial σ (Pol_101 K fun _ : ι => m + 1)) r ∈ (scaled_weight_polynomial_filtration p K ι
      m σ).F 0 := by
    classical
    intro r β
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ _
    · exact zero_mem _
  have h := MultivariatePolynomial_2.Mri_100.aeval_mem_complexity_filtration (R := K) (scaled_weight_polynomial_filtration p K ι m σ) (monotone_polynomial_filtration p K ι m σ) hK
    (fun v => (c : ℤ) * (p : ℤ) ^ v.2) f ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p
        ^ v.2) α : ℕ))
    (monomial α (1 : K)) (fun v _ => hf v) (fun a ha => by
      rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finsupp.weight_apply,
          Finsupp.weight_apply,
        Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun v _ => ?_)
      simp only [nsmul_eq_mul, smul_eq_mul]
      push_cast
      ring)
  rwa [aeval_monomial, map_one, one_mul] at h

theorem mem_weight_filtration_of_witt {P : Pol_101 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) ≤ γ * (p :
        ℝ) ^ m) :
    P ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1 γ := by
  refine mem_iff_support_weight_le.2 fun μ hμ => ?_
  have h1 := (MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 hP) μ hμ
  rw [MultivariatePolynomial_2.weight_int_cast] at h1
  have h2 := weight_mul_prime_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ =>
      le_rfl) Finset.univ μ
  have hind : (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset ι) : ι → ℝ) = 1 := funext fun l => by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
  rw [hind] at h2
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h3 : (Finsupp.weight (weighted_monomial_index p (m + 1) Finset.univ) μ : ℝ) ≤ γ * (p : ℝ) ^ m :=
    le_trans (by exact_mod_cast h1) hx
  have h4 : finrank_adjoin_le_card_of_galois_labels p 1 μ * (p : ℝ) ^ (m + 1) ≤ γ * (p : ℝ) ^ (m + 1) := by
    rw [← h2, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 hp.le
  exact le_of_mul_le_mul_right h4 (by positivity)
end analytic_regularity_hypothesis_2

theorem prime_polynomial_submodule_condition : polynomial_weight_condition_2 := by
  intro p _ K _ _ ι _ _ N m y Q γ coordinate_linear_map_2 hQ hNN σ c a ha β
  set f : Fin (N - 1) × ℕ → MvPolynomial σ (Pol_101 K fun _ : ι => m + 1) :=
    fun v => if v.2 ≤ m then (a v.1).coeff v.2 else 0 with hf
  have trace_bound_of_entry_bounds : ev K (fun _ : Fin N => m + 1) (witt_coordinate_lift_of_rows p K σ m N y a) Q =
      ev K (fun _ : Fin N => m + 1) (witt_coordinate_lift_of_rows p K σ m N y fun b => WittVector.mk p fun k => f
          (b, k)) Q := by
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) Q
    simp only [witt_coordinate_lift_of_rows, map_sum, map_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine TruncatedWittVector.ext fun k => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_mk]
    simp only [hf, if_pos (Nat.lt_succ_iff.1 k.2)]
  have hφ : ev K (fun _ : Fin N => m + 1) (witt_coordinate_lift_of_rows p K σ m N y fun b => WittVector.mk p fun k
      => f (b, k)) Q =
      aeval (R := Pol_101 K fun _ : ι => m + 1) f
        (ev K (fun _ : Fin N => m + 1) (witt_coordinate_lift_of_rows p K (Fin (N - 1) × ℕ) m N y (indexed_witt_vector_over_mv_polynomial p K m))
            Q) := by
    have h := map_coordinate_eval (K := K) ((aeval (R := Pol_101 K fun _ : ι => m + 1) f).restrictScalars K)
      (witt_coordinate_lift_of_rows p K (Fin (N - 1) × ℕ) m N y (indexed_witt_vector_over_mv_polynomial p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have exists_ad_nilpotent_eigenvector_of_row_pairings : WittCoordinateLift.map (((aeval (R := Pol_101 K fun _ : ι => m + 1) f).restrictScalars K :
        MvPolynomial (Fin (N - 1) × ℕ) (Pol_101 K fun _ : ι => m + 1) →ₐ[K] MvPolynomial σ (Pol_101 K fun _ :
            ι => m + 1)) :
          MvPolynomial (Fin (N - 1) × ℕ) (Pol_101 K fun _ : ι => m + 1) →+* MvPolynomial σ (Pol_101 K fun _ :
              ι => m + 1))
        (witt_coordinate_lift_of_rows p K (Fin (N - 1) × ℕ) m N y (indexed_witt_vector_over_mv_polynomial p K m)) =
          witt_coordinate_lift_of_rows p K σ m N y fun b => WittVector.mk p fun k => f (b, k) := by
      funext i
      rw [WittCoordinateLift.map, eval_substitution_of_eq_on_vars p K m y _ C f (fun v => by simp) (fun u => by simp)]
      rfl
    rw [h, exists_ad_nilpotent_eigenvector_of_row_pairings]
  have h_inj_66 : ∀ v, f v ∈ (scaled_weight_polynomial_filtration p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2) := by
    intro v β
    simp only [hf]
    split_ifs with wed_100
    · exact ha v.1 v.2 wed_100 β
    · rw [MvPolynomial.coeff_zero]; exact zero_mem _
  rw [trace_bound_of_entry_bounds, hφ, aeval_def, eval₂_eq, coeff_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  rw [MvPolynomial.algebraMap_eq, coeff_C_mul]
  refine Submodule.mul_mem_mul (witt_row_eval_vanishing p K m y Q coordinate_linear_map_2 hNN α) ?_
  refine mem_weight_filtration_of_witt p K ι m (monomial_weight_product p K ι m σ c f h_inj_66 α β) ?_
  have hw := witt_row_eval_support p K m y Q γ hQ α hα
  push_cast
  calc (c : ℝ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ)
      ≤ c * (γ * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg c)
    _ = c * γ * (p : ℝ) ^ m := by ring

end ExplicitBounds_1.EffectiveSubspace_1
