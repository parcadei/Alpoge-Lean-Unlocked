import P.MatrixWittCoordinates_M78864
import P.PrimeRingCriterion_M76977
import P.ExistsUniformTraceBound_M44118
import P.TruncateEqIffCoeffEq_M14500
import Q.ArithmeticAction_M31110
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

abbrev field_parameter_space (K : Type) [Field K] (m N : ℕ) : Type := Pol_101 K fun _ : Fin (N + 1) => m + 1

abbrev polynomial_family_type (K : Type) [Field K] (m N : ℕ) : Type := Pol_101 (field_parameter_space K m N) fun _ : Fin N => m + 1

def framed_exponent_polynomial (m N : ℕ) : RelationTerm fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩

def adjoint_span_size (p : ℕ) {ι : Type} {dep : ι → ℕ} (J : Mat_100 dep) : ℕ :=
  Finsupp.weight (fun v : RelationTerm dep => p ^ v.1.2) J

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem adjoint_span_size_eq_scaled_weight {ι : Type} {m : ℕ} (a : Mat_100 fun _ : ι => m + 1) :
    (adjoint_span_size p a : ℝ) = finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [adjoint_span_size, finrank_adjoin_le_card_of_galois_labels]
  | add a b ha hb =>
    have h1 : adjoint_span_size p (a + b) = adjoint_span_size p a + adjoint_span_size p b := map_add _ _ _
    have h2 : finrank_adjoin_le_card_of_galois_labels p 1 (a + b) = finrank_adjoin_le_card_of_galois_labels p 1 a + finrank_adjoin_le_card_of_galois_labels p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [adjoint_span_size, finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
        one_mul, exists_monic_division_degree_bound]
    push_cast
    field_simp
    ring

theorem aeval_scaled_monomial {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra
    K B]
    (c : B) (J : Mat_100 dep) :
    ev K dep (fun l => WittVector.teichmuller p (C c : Pol_101 B dep) * exists_universal_support_polynomial p dep B l) (monomial J 1) =
      C (c ^ adjoint_span_size p J) * monomial J 1 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [adjoint_span_size]
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : Pol_101 K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul, one_mul]
    have h : (monomial (a + b) 1 : Pol_101 B dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul, one_mul]
    have hw : adjoint_span_size p (a + b) = adjoint_span_size p a + adjoint_span_size p b := map_add _ _ _
    rw [hK, h, map_mul, ha, hb, hw, pow_add, map_mul]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial]
    simp only [map_pow, ev_variable]
    rw [MultivariatePolynomial_2.teichmuller_mul_coeff_2, MultivariatePolynomialTheory.support_polynomial_top_coeff]
    simp only [adjoint_span_size, Finsupp.weight_single, smul_eq_mul, map_pow]
    ring

theorem truncate_witt_map_eval {N m : ℕ} {S : Type} [CommRing S] [Algebra K S]
    (ChainMatrixConditions : Matrix (Fin N) (Fin N) (WittVector p K)) (x : WittCoordinateLift p (Fin N) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (WittCoordinateLift.map (ev K (fun _ : Fin N => m + 1) x : (Pol_101 K fun _ : Fin N => m + 1) →+* S)
          (matrix_witt_coordinates p K m N ChainMatrixConditions) i) =
      WittVector.truncate (m + 1) (∑ j, WittVector.map (algebraMap K S) (ChainMatrixConditions i j) * x j) := by
  have hC : ∀ c : WittVector p K,
      WittVector.map (ev K (fun _ : Fin N => m + 1) x : (Pol_101 K fun _ : Fin N => m + 1) →+* S)
        (WittVector.map (C : K →+* Pol_101 K fun _ : Fin N => m + 1) c) = WittVector.map (algebraMap K
            S) c := by
    intro c
    ext n
    simp only [WittVector.map_coeff, RingHom.coe_coe]
    exact (ev K (fun _ : Fin N => m + 1) x).commutes _
  simp only [WittCoordinateLift.map, matrix_witt_coordinates, map_sum, map_mul, hC]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact truncate_eval_universal_witt (K := K) (dep := fun _ : Fin N => m + 1) x j

theorem witt_eval_extended_coordinates {N m : ℕ} {S : Type} [CommRing S] [Algebra K S] (e : Fin N → ℕ)
    (W : WittCoordinateLift p (Fin (N + 1)) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (WittCoordinateLift.map (ev K (fun _ : Fin (N + 1) => m + 1) W : (Pol_101 K fun _ : Fin (N + 1) => m + 1) →+* S)
          (witt_monomial_lift p K m N e) i) =
      WittVector.truncate (m + 1) (W 0 ^ e i * W i.succ) := by
  simp only [WittCoordinateLift.map, witt_monomial_lift, map_mul, map_pow]
  congr 1
  · exact congrArg (· ^ e i) (truncate_eval_universal_witt (K := K) (dep := fun _ : Fin (N + 1) => m + 1) W 0)
  · exact truncate_eval_universal_witt (K := K) (dep := fun _ : Fin (N + 1) => m + 1) W i.succ

end

theorem polynomial_evaluation_condition_holds_2 : weighted_atlas_submodule_membership := by
  intro p _ K _ _ N r₁ m c ChainMatrixConditions e P σ dif_105 he hQ I hI
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  set R := (m + 1) * r₁ with hR
  set k := ⌈σ * (p : ℝ) ^ m⌉₊
  set t : field_parameter_space K m N := X (framed_exponent_polynomial m N) with ht
  set Q : field_parameter_space K m N := ev K _ (witt_monomial_lift p K m N e) (ev K _ (matrix_witt_coordinates p K m N ChainMatrixConditions) P) with h_loc_22225
  have hQa : Q ∈ Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (framed_exponent_polynomial m N) k}) := by
    rw [mem_ideal_span_monomial_image]
    rw [weighted_atlas_submodule, mem_restrictSupport_iff] at hQ
    intro a ha
    refine ⟨_, rfl, Finsupp.single_le_iff.2 (Nat.ceil_le.2 ?_)⟩
    have h := hQ (Finset.mem_coe.2 ha)
    exact (le_div_iff₀ hp).1 h
  set ι₀ : field_parameter_space K m N →ₐ[K] polynomial_family_type K m N := IsScalarTower.toAlgHom K _ _
  have h_loc_12170 : ∀ b, ι₀ b = C b := fun b => rfl
  set successor_subspace : WittVector p (polynomial_family_type K m N) :=
    WittVector.map (ι₀ : field_parameter_space K m N →+* polynomial_family_type K m N) (exists_universal_support_polynomial p (fun _ : Fin (N + 1) => m + 1) K
        0) with h_mem_758
  set specialized_y_eq_d : Fin N → WittVector p (polynomial_family_type K m N) := fun j =>
    WittVector.map (ι₀ : field_parameter_space K m N →+* polynomial_family_type K m N) (exists_universal_support_polynomial p (fun _ : Fin (N + 1) => m + 1) K
        j.succ)
  set τ : WittVector p (polynomial_family_type K m N) := WittVector.teichmuller p (ι₀ t) with hτ
  set FilteredCoefficientConditions : Matrix (Fin N) (Fin N) (WittVector p (polynomial_family_type K m N)) :=
    ChainMatrixConditions.map (WittVector.map (algebraMap K (polynomial_family_type K m N)))
  set ε : WittCoordinateLift p (Fin N) (polynomial_family_type K m N) := exists_universal_support_polynomial p (fun _ : Fin N => m + 1) (field_parameter_space K m N)
  set ε' : Fin N → WittVector p (polynomial_family_type K m N) := Matrix.mulVec FilteredCoefficientConditions⁻¹ ε with hε'
  set Y : Fin N → WittVector p (polynomial_family_type K m N) := fun j =>
    specialized_y_eq_d j + τ ^ ((m + 1) * (r₁ - e j)) * witt_vector_transform p (m + 1) successor_subspace ^ e j * ε' j with hY
  set W : WittCoordinateLift p (Fin (N + 1)) (polynomial_family_type K m N) := Fin.cons successor_subspace Y
  set η : WittCoordinateLift p (Fin N) (polynomial_family_type K m N) := fun l =>
    WittVector.teichmuller p (C (t ^ R) : polynomial_family_type K m N) * exists_universal_support_polynomial p (fun _ : Fin N => m + 1) (field_parameter_space K
        m N) l with hη
  set h_le_963 : WittCoordinateLift p (Fin N) (polynomial_family_type K m N) :=
    WittCoordinateLift.map (ev K (fun _ : Fin N => m + 1) (WittCoordinateLift.map (ι₀ : field_parameter_space K m N →+* polynomial_family_type K m N) (witt_monomial_lift p K
        m N e)) :
      (Pol_101 K fun _ : Fin N => m + 1) →+* polynomial_family_type K m N) (matrix_witt_coordinates p K m N ChainMatrixConditions) with h_loc_8389
  have h_loc_2399 : successor_subspace.coeff 0 = ι₀ t := by
    rw [h_mem_758, WittVector.map_coeff, ht]
    exact congrArg _ (MultivariatePolynomialTheory.support_polynomial_top_coeff (p := p) (K := K) (framed_exponent_polynomial m N))
  have h_loc_6437 : WittVector.truncate (m + 1) successor_subspace * WittVector.truncate (m + 1) (witt_vector_transform p (m + 1)
      successor_subspace) =
      WittVector.truncate (m + 1) τ ^ (m + 1) := by
    rw [← map_mul, ← map_pow, MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq]
    intro j hj
    rw [prime_ring_criterion_1 p _ (m + 1) successor_subspace j hj, h_loc_2399, hτ]
  have hunit : IsUnit FilteredCoefficientConditions.det := by
    have h : FilteredCoefficientConditions.det = WittVector.map (algebraMap K (polynomial_family_type K m N)) ChainMatrixConditions.det := (RingHom.map_det _
        ChainMatrixConditions).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ dif_105).map _
  have hinv : ∀ i, ∑ j, FilteredCoefficientConditions i j * ε' j = ε i := by
    intro i
    have h : Matrix.mulVec FilteredCoefficientConditions ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have h_loc_5629 : ∀ j, WittVector.truncate (m + 1) (successor_subspace ^ e j * Y j) =
      WittVector.truncate (m + 1) (successor_subspace ^ e j * specialized_y_eq_d j) +
        WittVector.truncate (m + 1) (τ ^ R) * WittVector.truncate (m + 1) (ε' j) := by
    intro j
    have h_loc_9674 : R = (m + 1) * e j + (m + 1) * (r₁ - e j) := by
      rw [hR, ← mul_add, Nat.add_sub_cancel' (he j)]
    have h_mem_354 : WittVector.truncate (m + 1) τ ^ R =
        (WittVector.truncate (m + 1) successor_subspace * WittVector.truncate (m + 1) (witt_vector_transform p (m + 1)
            successor_subspace)) ^ e j *
          WittVector.truncate (m + 1) τ ^ ((m + 1) * (r₁ - e j)) := by
      rw [h_loc_6437, ← pow_mul, ← pow_add, ← h_loc_9674]
    simp only [hY, mul_add, map_add, map_mul, map_pow]
    rw [h_mem_354]
    ring
  have h_mem_354 : WittVector.teichmuller p (C (t ^ R) : polynomial_family_type K m N) = τ ^ R := by
    have h : (C (t ^ R) : polynomial_family_type K m N) = ι₀ t ^ R := by rw [h_loc_12170, map_pow]
    rw [h, map_pow]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ i, WittVector.truncate (m + 1)
      (WittCoordinateLift.map (ev K (fun _ : Fin N => m + 1)
        (WittCoordinateLift.map (ev K (fun _ : Fin (N + 1) => m + 1) W : field_parameter_space K m N →+* polynomial_family_type K m N) (witt_monomial_lift p
            K m N e)) :
          (Pol_101 K fun _ : Fin N => m + 1) →+* polynomial_family_type K m N) (matrix_witt_coordinates p K m N ChainMatrixConditions) i) =
      WittVector.truncate (m + 1) ((h_le_963 + η) i) := by
    intro i
    have hz : WittVector.truncate (m + 1) (h_le_963 i) =
        ∑ j, WittVector.truncate (m + 1) (FilteredCoefficientConditions i j) * WittVector.truncate (m + 1) (successor_subspace ^ e j * specialized_y_eq_d
            j) := by
      rw [h_loc_8389, truncate_witt_map_eval, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      congr 1
      simp only [WittCoordinateLift.map, witt_monomial_lift, map_mul, map_pow]
      rfl
    have complex_coordinates : η i = τ ^ R * ε i := by rw [hη, h_mem_354]
    calc _ = ∑ j, WittVector.truncate (m + 1) (FilteredCoefficientConditions i j) * WittVector.truncate (m + 1) (successor_subspace ^ e j * Y
           j) := by
          rw [truncate_witt_map_eval, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, witt_eval_extended_coordinates]
          rfl
      _ = ∑ j, (WittVector.truncate (m + 1) (FilteredCoefficientConditions i j) * WittVector.truncate (m + 1) (successor_subspace ^ e j * specialized_y_eq_d
          j) +
            WittVector.truncate (m + 1) (τ ^ R) *
              (WittVector.truncate (m + 1) (FilteredCoefficientConditions i j) * WittVector.truncate (m + 1) (ε' j))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h_loc_5629 j]
          ring
      _ = WittVector.truncate (m + 1) ((h_le_963 + η) i) := by
          rw [Pi.add_apply, map_add, hz, complex_coordinates, map_mul, ← hinv i, map_sum, Finset.sum_add_distrib,
              Finset.mul_sum]
          simp only [map_mul]
  have hG : ev K (fun _ : Fin (N + 1) => m + 1) W Q = ev K (fun _ : Fin N => m + 1) (h_le_963 + η) P := by
    rw [h_loc_22225, map_coordinate_eval, map_coordinate_eval]
    exact DFunLike.congr_fun (ev_eq_of_truncate_eq exists_ad_nilpotent_eigenvector_of_row_pairings) P
  have hgen : ev K (fun _ : Fin (N + 1) => m + 1) W (monomial (Finsupp.single (framed_exponent_polynomial m N) k) 1) =
      C (monomial (Finsupp.single (framed_exponent_polynomial m N) k) 1) := by
    rw [← X_pow_eq_monomial, map_pow, map_pow, ev_variable]
    congr 1
  have h_loc_24264 : ev K (fun _ : Fin N => m + 1) (h_le_963 + η) P ∈
      Ideal.map (C : field_parameter_space K m N →+* polynomial_family_type K m N)
        (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (framed_exponent_polynomial m N) k})) := by
    have h_le_3994 : ev K (fun _ : Fin (N + 1) => m + 1) W Q ∈
        Ideal.map (C : field_parameter_space K m N →+* polynomial_family_type K m N)
          (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (framed_exponent_polynomial m N) k})) := by
      have hQs : Q ∈ Ideal.span {(monomial (Finsupp.single (framed_exponent_polynomial m N) k) 1 : field_parameter_space K m N)} := by
        rw [← Set.image_singleton (f := fun s => monomial s (1 : K))]
        exact hQa
      obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 hQs
      rw [show Q = f * monomial (Finsupp.single (framed_exponent_polynomial m N) k) 1 from hf.symm, map_mul, hgen]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl, rfl⟩))
    exact hG ▸ h_le_3994
  have h_loc_20425 : ∀ J, ev K (fun _ : Fin N => m + 1) h_le_963 (D p K J P) =
      ι₀ (ev K _ (witt_monomial_lift p K m N e) (ev K _ (matrix_witt_coordinates p K m N ChainMatrixConditions) (D p K J P))) := by
    intro J
    rw [map_coordinate_eval ι₀ (witt_monomial_lift p K m N e), map_coordinate_eval]
  have h_le_3595 : ∀ J, ev K (fun _ : Fin N => m + 1) h_le_963 (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (witt_monomial_lift p K m N e) (ev K _ (matrix_witt_coordinates p K m N ChainMatrixConditions) (D p K J P)) *
        (t ^ R) ^ adjoint_span_size p J) := by
    intro J
    rw [h_loc_20425, hη, aeval_scaled_monomial, h_loc_12170, ← mul_assoc, ← map_mul, C_mul_monomial,
        mul_one]
  have h_loc_16179 : (ev K (fun _ : Fin N => m + 1) (h_le_963 + η) P).coeff I =
      ev K _ (witt_monomial_lift p K m N e) (ev K _ (matrix_witt_coordinates p K m N ChainMatrixConditions) (D p K I P)) * (t ^
          R) ^ adjoint_span_size p I := by
    rw [exists_eval_sub_eq_sum h_le_963 η P (Finset.subset_insert I _), coeff_sum]
    simp only [h_le_3595, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, if_true]
  have h_mem_1752 := MvPolynomial.mem_map_C_iff.1 h_loc_24264 I
  rw [h_loc_16179, mem_ideal_span_monomial_image] at h_mem_1752
  rw [weighted_atlas_submodule, mem_restrictSupport_iff]
  intro a ha
  have hmem : a + Finsupp.single (framed_exponent_polynomial m N) (R * adjoint_span_size p I) ∈
      (ev K _ (witt_monomial_lift p K m N e) (ev K _ (matrix_witt_coordinates p K m N ChainMatrixConditions) (D p K I P)) *
        (t ^ R) ^ adjoint_span_size p I).support := by
    rw [mem_support_iff, ← pow_mul, ht, X_pow_eq_monomial, coeff_mul_monomial, mul_one]
    exact mem_support_iff.1 ha
  obtain ⟨s, hs, hle⟩ := h_mem_1752 _ hmem
  rw [Set.mem_singleton_iff] at hs
  subst hs
  have hk' : k ≤ a (framed_exponent_polynomial m N) + R * adjoint_span_size p I := by
    simpa using Finsupp.single_le_iff.1 hle
  have h1 : σ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have h2 : (k : ℝ) ≤ a (framed_exponent_polynomial m N) + ((m : ℝ) + 1) * r₁ * (finrank_adjoin_le_card_of_galois_labels p 1 I * (p : ℝ) ^ m) := by
    have h := (Nat.cast_le (α := ℝ)).2 hk'
    rw [Nat.cast_add, Nat.cast_mul, adjoint_span_size_eq_scaled_weight, hR] at h
    push_cast at h
    linarith
  have exists_weighted_homogeneous_monic_relation : ((m : ℝ) + 1) * r₁ * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (m + 1) * (r₁ + 1) * c := by
    have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * r₁ := by positivity
    calc ((m : ℝ) + 1) * r₁ * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ ((m : ℝ) + 1) * r₁ * c := mul_le_mul_of_nonneg_left hI h0
      _ ≤ _ := by nlinarith
  change _ ≤ (a (framed_exponent_polynomial m N) : ℝ) / (p : ℝ) ^ m
  rw [le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right exists_weighted_homogeneous_monic_relation hp.le]

end ExplicitBounds_1.EffectiveSubspace_1
