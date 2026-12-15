import P.ExistsUniformRelationBounds_M72764
import P.ExistsUniformTraceBound_M44118
import P.MemIffSupportWeightLe_M28137
import P.MemBinaryWeightFiltrationOfLe_M67784

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

namespace PolynomialMaps
open Ari_102.Pri_101.PolynomialElimination_2.Alg_101 (meb_100 mem_weight_filtration_2 witt_eval_mem_weighted_submodule mem_filtration_of_lt univ_coefficient_eq_one coefficient_bound_nonneg)

section gen
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ}
  {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {γ : ℝ}

theorem witt_coefficient_condition_sub {S : Type} [CommRing S] {Φ : MultivariatePolynomial_2.Mri_100 S} {g : ℤ} {a b : WittVector p S}
    (ha : MultivariatePolynomial_2.witt_coefficient_condition Φ g m a) (hb : MultivariatePolynomial_2.witt_coefficient_condition Φ g m b) : MultivariatePolynomial_2.witt_coefficient_condition Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.exi_106

theorem witt_coefficient_filtration_bound {S : Type} [CommRing S] [Algebra K S] {Φ : MultivariatePolynomial_2.Mri_100 S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : WittCoordinateLift p σ S} {g : ℤ} (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition Φ g m (z l))
    (I : Mat_100 (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (exists_ring_maps_with_nilpotent_images p I l : ℤ)) :=
  witt_eval_mem_filtration Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

theorem cast_weight_sum_div_prime_pow (g : ℤ) (I : Mat_100 (fun _ : σ => m + 1)) :
    ((g * ∑ l, (exists_ring_maps_with_nilpotent_images p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * finrank_adjoin_le_card_of_galois_labels p 1 I := by
  rw [adjoint_weight_one_eq_sum]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem eval_monomial_mem_filtration (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : WittCoordinateLift p σ (Pol_101 K dep)} {g : ℤ}
    (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p dep K (m + 1) T) g m (z l)) (I : Mat_100 (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ weight_filtration_1 p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (g * finrank_adjoin_le_card_of_galois_labels p 1 I) := by
  rw [← cast_weight_sum_div_prime_pow]
  exact mem_weight_filtration_2 hn (witt_coefficient_filtration_bound (Φ := witt_coefficient_filtration p dep K (m + 1) T) (MultivariatePolynomial_2.monotone_weight_filtration _)
    (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) hz I c)

theorem weight_filtration_of_degree (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : WittCoordinateLift p σ (Pol_101 K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p dep K (m + 1) T) g m (z l)) {A : Pol_101 K (fun _ : σ => m + 1)}
    (hA : A ∈ weight_filtration_1 p _ K 1 γ) : ev K _ z A ∈ weight_filtration_1 p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => meb_100 (fun _ => le_rfl) ?_ (eval_monomial_mem_filtration hn hz a _)
  exact mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hA a ha) (by exact_mod_cast hg)

theorem witt_complexity_of_weight_bound (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : WittCoordinateLift p ι K} {z : WittCoordinateLift p σ (Pol_101 K dep)}
    (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration dep K (m + 1) T y) (-1) m (z l)) {I : Mat_100 (fun _ : σ => m + 1)}
    (hI : γ < finrank_adjoin_le_card_of_galois_labels p 1 I) : ev K _ z (monomial I 1) ∈ weight_filtration_submodule dep K y (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) γ := by
  have h := witt_coefficient_filtration_bound (K := K) (Φ := witt_complexity_filtration dep K (m + 1) T y)
    (fun _ _ hxy _ hP => MultivariatePolynomial_2.monotone_weight_filtration _ hxy hP)
    (fun c => by
      show trdeg_of_independent_coordinate_polynomials dep K y (algebraMap K _ c) ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K _).F 0
      rw [AlgHom.commutes]
      exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) hz I 1
  rw [neg_mul] at h
  have h' := witt_eval_mem_weighted_submodule hn h
  rw [cast_weight_sum_div_prime_pow, Int.cast_one, one_mul] at h'
  exact mem_filtration_of_lt hI h'
end gen

private theorem lattice_pair_membership {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N} (x₀ : BoundedLatticePairs (SevenIndexConstraint ι V)) (l : List (BoundedLatticePairs (SevenIndexConstraint ι V)))
    (h0 : q ∈ dual_lattice_submodule p dep N y x₀) (hl : ∀ w ∈ l, q ∈ dual_lattice_submodule p dep N y w) : q ∈ dual_lattice_submodule p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ dual_lattice_submodule p dep N y a ⊓ dual_lattice_submodule p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩


section homogeneous_system_of_integral_extension
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def definable_exists_of_reindexing (i : Fin s) : WittCoordinateLift p ι (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ (m + 1) s)) :=
  fun l => summand_level_hypotheses (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def summand_witt_lift : WittCoordinateLift p ι (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ (m + 1) s)) :=
  fun l => summand_level_hypotheses (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem summand_reindex (i : Fin s) : definable_exists_of_reindexing (ι := ι) (κ := κ) (φ := φ) (m := m) p i + exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := m + 1) p i =
    summand_witt_lift (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, definable_exists_of_reindexing, summand_witt_lift, exists_uniform_relation_bounds]
  abel

theorem eval_summand_witt_lift (C : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1)) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (summand_witt_lift (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (summand_witt_lift (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) =
      exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p (m + 1) := by
    refine algHom_ext fun v => ?_
    rw [ev_variable, exists_map_of_aeval_eq_zero_iff, rename_X]
    show (exists_universal_support_polynomial p (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl v.1.1)).coeff v.1.2 = _
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < summand_degree ι κ φ (m + 1) s (.inl v.1.1) from v.2)]
    rfl
  rw [this]

theorem exists_uniform_level_reindexing (i : Fin s) (C : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1)) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (definable_exists_of_reindexing (ι := ι) (κ := κ) (φ := φ) (m := m) p i) C =
      summand_algebra_map (κ := κ) (φ := φ) p i C := by
  have : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (definable_exists_of_reindexing (ι := ι) (κ := κ) (φ := φ) (m := m) p i) =
      summand_algebra_map (κ := κ) (φ := φ) p i := by
    refine algHom_ext fun v => ?_
    rw [ev_variable, summand_algebra_map, rename_X]
    show (exists_universal_support_polynomial p (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < summand_degree ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]

private theorem prime_family_index_le : ∀ t, summand_degree ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold summand_degree
  split <;> omega

theorem witt_coefficient_condition_of_variables (T : Finset (CompatibleLevelOperators ι κ φ s)) (t : CompatibleLevelOperators ι κ φ s) (ht : summand_degree ι κ φ (m + 1) s t = m + 1) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (summand_level_hypotheses (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (witt_coeff_universal_support T t m).ideal_morphism_transport (by rw [ht, Nat.sub_self, pow_zero])

theorem top_degree_summand_bound (T : Finset (CompatibleLevelOperators ι κ φ s)) (t : CompatibleLevelOperators ι κ φ s) (ht : summand_degree ι κ φ (m + 1) s t = m + 1) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) T) 1 m
      (summand_level_hypotheses (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (witt_coefficient_condition_of_variables T t ht).mono (MultivariatePolynomial_2.monotone_weight_filtration _) (by split_ifs <;> norm_num)

theorem level_operator_weight_bound (T : Finset (CompatibleLevelOperators ι κ φ s)) (i : Fin s) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) T) 1 m
      (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  witt_coefficient_condition_sub (top_degree_summand_bound T _ rfl) (top_degree_summand_bound T _ rfl)

theorem summand_witt_coeff_bound (i : Fin s) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) Finset.univ) 1 m
      (definable_exists_of_reindexing (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) :=
  (witt_coefficient_condition_of_variables Finset.univ _ rfl).ideal_morphism_transport (by simp)

theorem summand_witt_coeff_bound_of_lt {i i' : Fin s} (hi : i' < i) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (valuation_test_family κ i')) 0 m
      (definable_exists_of_reindexing (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : CompatibleLevelOperators ι κ φ s) ∉ valuation_test_family κ i' := by
    simp [valuation_test_family, not_le.2 hi]
  exact (witt_coefficient_condition_of_variables (valuation_test_family κ i') _ rfl).ideal_morphism_transport (by simp [h])

theorem inl_mem_valuation_family (i : Fin s) (l : ι) : (.inl l : CompatibleLevelOperators ι κ φ s) ∈ valuation_test_family κ i := by
  simp [valuation_test_family]

theorem indexed_mem_valuation_family (i : Fin s) (l : ι) : (.inr (.inr (.inr (.inl (i, l)))) : CompatibleLevelOperators ι κ φ s) ∈ valuation_test_family κ i := by
  simp [valuation_test_family]

theorem padic_transform_successor (i : Fin s) (y : CompatibleLevelOperators ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)]) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (valuation_test_family κ i) (integer_witt_lift p _ y)) (-1) m
      (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  have hm := witt_coordinate_difference (dep := summand_degree ι κ φ (m + 1) s) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := m + 1) (valuation_test_family κ i)
    (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) y) (.inl l : CompatibleLevelOperators ι κ φ s) (show m < summand_degree ι κ φ (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := witt_coordinate_difference (dep := summand_degree ι κ φ (m + 1) s) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (n := m + 1) (valuation_test_family κ i)
    (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) y) (.inr (.inr (.inr (.inl (i, l)))) : CompatibleLevelOperators ι κ φ s)
    (show m < summand_degree ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  rw [if_pos (inl_mem_valuation_family i l)] at hm
  rw [if_pos (indexed_mem_valuation_family i l)] at hc
  have e1 : -(p : ℤ) ^ (m + 1 - summand_degree ι κ φ (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - summand_degree ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  rw [WittCoordinateLift.map_integer_witt_lift] at hm hc
  have hE : MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (valuation_test_family κ i) (integer_witt_lift p _ y)) (-1) m
      (integer_witt_lift p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ (m + 1) s)) y (.inl l) -
        integer_witt_lift p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have h1 : WittVector.truncate (m + 1)
          (integer_witt_lift p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) =
        WittVector.truncate (m + 1) (integer_witt_lift p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ (m + 1) s)) (fun _ : CompatibleLevelOperators ι κ φ s => y (.inl l))
          (.inr (.inr (.inr (.inl (i, l)))))) :=
      witt_lift_truncate_congr (hy l)
    have ht : WittVector.truncate (m + 1)
        (integer_witt_lift p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ (m + 1) s)) y (.inl l) -
          integer_witt_lift p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, h1, sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have key : exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := m + 1) p i l =
      ((exists_universal_support_polynomial p (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl l) -
          integer_witt_lift p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ (m + 1) s)) y (.inl l)) -
        (exists_universal_support_polynomial p (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inr (.inr (.inr (.inl (i, l))))) -
          integer_witt_lift p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l))))))) +
      (integer_witt_lift p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ (m + 1) s)) y (.inl l) -
        integer_witt_lift p (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [exists_uniform_relation_bounds, summand_level_hypotheses]
    abel
  rw [key]
  exact (witt_coefficient_condition_sub hm hc).add hE
end homogeneous_system_of_integral_extension

end PolynomialMaps

open Ari_102.Pri_101.PolynomialElimination_2.Alg_101 (meb_100 coefficient_bound_nonneg) in
theorem polynomial_size_condition_holds : lattice_compatibility_of_monomial_remainder := by
  intro h_arg_12042 ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' _ _ hcong i C A bounded_automorphy_condition ana_102 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have h_loc_8952 : exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p (m + 1) C =
      ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support,
        summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) := by
    rw [← PolynomialMaps.eval_summand_witt_lift (κ := κ) (φ := φ) (m := m) (s := s) (p := p) C,
      ← PolynomialMaps.summand_reindex (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      exists_eval_sub_eq_sum _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [PolynomialMaps.exists_uniform_level_reindexing]
  have exists_weighted_homogeneous_monic_relation : ∀ J : Mat_100 (fun _ : ι => m + 1),
      summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        weight_filtration_1 p _ _ 1 bounded_automorphy_condition := by
    intro J
    have hB := PolynomialMaps.weight_filtration_of_degree (PolynomialMaps.prime_family_index_le (ι := ι) (κ := κ) (φ := φ) (s := s)) zero_le_one
      (PolynomialMaps.summand_witt_coeff_bound (p := p) i) (derivative_mem_weight_filtration_2 J hC)
    have hH := PolynomialMaps.eval_monomial_mem_filtration (PolynomialMaps.prime_family_index_le (ι := ι) (κ := κ) (φ := φ) (s := s))
      (PolynomialMaps.level_operator_weight_bound (p := p) Finset.univ i) J 1
    rw [PolynomialMaps.exists_uniform_level_reindexing, Ari_102.Pri_101.PolynomialElimination_2.Alg_101.univ_coefficient_eq_one] at hB
    rw [Ari_102.Pri_101.PolynomialElimination_2.Alg_101.univ_coefficient_eq_one] at hH
    exact meb_100 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mul_mem_weight_filtration_add_2 hB hH)
  have hoff : ∀ J : Mat_100 (fun _ : ι => m + 1), finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N → ∀ i' : Fin s, i' < i →
      summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i')) (2 * period_point_functional k s * N) := by
    intro J blo_104 i' hi'
    have hB := PolynomialMaps.weight_filtration_of_degree (PolynomialMaps.prime_family_index_le (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (PolynomialMaps.summand_witt_coeff_bound_of_lt (p := p) hi') (derivative_mem_weight_filtration_2 J hC)
    have hH := PolynomialMaps.eval_monomial_mem_filtration (PolynomialMaps.prime_family_index_le (ι := ι) (κ := κ) (φ := φ) (s := s))
      (PolynomialMaps.level_operator_weight_bound (p := p) (valuation_test_family κ i') i) J 1
    rw [PolynomialMaps.exists_uniform_level_reindexing] at hB
    exact meb_100 (fun _ => le_rfl) (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact blo_104)
      (mul_mem_weight_filtration_add_2 hB hH)
  refine ⟨(eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter (fun J => finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
    fun J blo_104 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 blo_104).2
    exact ⟨hJ', exists_weighted_homogeneous_monic_relation J, hoff J hJ'⟩
  ·
    have hsplit : exists_map_of_aeval_eq_zero_iff (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
        ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter
            (fun J => finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
          summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter
            (fun J => ¬ finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
          summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A := by
      rw [h_loc_8952, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support (fun J => finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have h_loc_22810 : ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter
            (fun J => ¬ finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
          summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        uniform_projective_property p (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N :=
      Submodule.sum_mem _ fun J _ => mem_weighted_submodule_iff_support.2 fun a ha => (mem_iff_support_weight_le.1 (mul_mem_weight_filtration_add_2 (exists_weighted_homogeneous_monic_relation J) hA) a ha).trans_lt hN
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ g : ι → Fin (derivation_pairing ι (m + 1) s k + 1),
        ∑ J ∈ (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support.filter
            (fun J => ¬ finrank_adjoin_le_card_of_galois_labels p 1 J ≤ 2 * period_point_functional k s * N),
          summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
            ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (exists_uniform_relation_bounds (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        weight_filtration_submodule (summand_degree ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (integer_witt_lift p _ (y' (.inr (.inr (i, g))))) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i))
          (2 * period_point_functional k s * N) := by
      intro g
      have hy : ∀ l, y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
          y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
        intro l
        have h1 := hcong (.inr (.inr (i, g))) (.inl l)
        have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
        have e : integer_constraint_entry (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
            integer_constraint_entry (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inl l) := by
          simp [integer_constraint_entry]
        rw [e] at h2
        exact h2.trans h1.symm
      refine Submodule.sum_mem _ fun J blo_104 => ?_
      have hJ' : 2 * period_point_functional k s * N < finrank_adjoin_le_card_of_galois_labels p 1 J := not_le.1 (Finset.mem_filter.1 blo_104).2
      have hI := PolynomialMaps.witt_complexity_of_weight_bound (PolynomialMaps.prime_family_index_le (ι := ι) (κ := κ) (φ := φ) (s := s))
        (PolynomialMaps.padic_transform_successor (p := p) i _ hy) hJ'
      have := mul_mem_weight_filtration_of_left_mem (coefficient_bound_nonneg _) hI (summand_algebra_map (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) * A)
      convert this using 1
      ring
    refine ⟨h_loc_22810, ?_⟩
    unfold map_111
    refine PolynomialMaps.lattice_pair_membership _ _ (exists_ad_nilpotent_eigenvector_of_row_pairings _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact exists_ad_nilpotent_eigenvector_of_row_pairings g

end w_arith.ConstantTuple_1
