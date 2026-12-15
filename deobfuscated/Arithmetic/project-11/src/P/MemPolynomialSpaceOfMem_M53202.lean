import P.NumberFieldPolynomialProperty_M87160
import P.ExistsUniformTraceBound_M44118
import P.MemIffSupportWeightLe_M28137
import P.MemBinaryWeightFiltrationOfLe_M67784
import P.RealPlaceFactorEq_M33131

section

noncomputable section
namespace ExplicitBounds_1.ArithmeticGrowth
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.PolynomialElimination_2.Alg_101 (meb_100 mem_weight_filtration_2 witt_eval_mem_weighted_submodule mem_filtration_of_lt
  univ_coefficient_eq_one coefficient_bound_nonneg)

section polynomial_bifiltration
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ}
  {L : Type} [DecidableEq L] {dep : L → ℕ} {K : Type} [CommRing K] {γ : ℝ}

private theorem witt_coefficient_sub {S : Type} [CommRing S] {Φ : MultivariatePolynomial_2.Mri_100 S} {g : ℤ} {a b : WittVector p S}
    (ha : MultivariatePolynomial_2.witt_coefficient_condition Φ g m a) (hb : MultivariatePolynomial_2.witt_coefficient_condition Φ g m b) : MultivariatePolynomial_2.witt_coefficient_condition Φ g m (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.exi_106

private theorem witt_coeff_condition_of_substitution [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S]
    [Algebra K S] {Φ : MultivariatePolynomial_2.Mri_100 S} (hm : Monotone Φ.F) (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0)
    {z : WittCoordinateLift p σ S} {g : ℤ} (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition Φ g m (z l)) (I : Mat_100 (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (exists_ring_maps_with_nilpotent_images p I l : ℤ)) :=
  witt_eval_mem_filtration Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

private theorem normalized_prime_weight_identity [Fintype σ] [DecidableEq σ] (g : ℤ)
    (I : Mat_100 (fun _ : σ => m + 1)) :
    ((g * ∑ l, (exists_ring_maps_with_nilpotent_images p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * finrank_adjoin_le_card_of_galois_labels p 1 I := by
  rw [adjoint_weight_one_eq_sum]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem eval_monomial_mem [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {z : WittCoordinateLift p σ (Pol_101 K dep)} {g : ℤ} (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p dep K (m + 1) T) g m (z l))
    (I : Mat_100 (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ weight_filtration_1 p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (g * finrank_adjoin_le_card_of_galois_labels p 1 I) := by
  classical
  have := Fintype.ofFinite σ
  rw [← normalized_prime_weight_identity]
  exact mem_weight_filtration_2 hn (witt_coeff_condition_of_substitution (Φ := witt_coefficient_filtration p dep K (m + 1) T)
    (MultivariatePolynomial_2.monotone_weight_filtration _) (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) hz I c)

theorem witt_filtration_substitution [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {z : WittCoordinateLift p σ (Pol_101 K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p dep K (m + 1) T) g m (z l)) {A : Pol_101 K (fun _ : σ => m + 1)}
    (hA : A ∈ weight_filtration_1 p _ K 1 γ) :
    ev K _ z A ∈ weight_filtration_1 p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => meb_100 (fun _ => le_rfl) ?_
    (eval_monomial_mem hn hz a _)
  exact mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hA a ha) (by exact_mod_cast hg)

theorem adjoint_span_weight_estimate [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {y : WittCoordinateLift p L K} {z : WittCoordinateLift p σ (Pol_101 K dep)}
    (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration dep K (m + 1) T y) (-1) m (z l)) {I : Mat_100 (fun _ : σ => m + 1)}
    (hI : γ < finrank_adjoin_le_card_of_galois_labels p 1 I) :
    ev K _ z (monomial I 1) ∈ weight_filtration_submodule dep K y (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) γ := by
  classical
  have := Fintype.ofFinite σ
  have h := witt_coeff_condition_of_substitution (K := K) (Φ := witt_complexity_filtration dep K (m + 1) T y)
    (fun _ _ hxy _ hP => MultivariatePolynomial_2.monotone_weight_filtration _ hxy hP)
    (fun c => by
      change trdeg_of_independent_coordinate_polynomials dep K y (algebraMap K _ c) ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K _).F 0
      rw [AlgHom.commutes]
      exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) hz I 1
  rw [neg_mul] at h
  have h' := witt_eval_mem_weighted_submodule hn h
  rw [normalized_prime_weight_identity, Int.cast_one, one_mul] at h'
  exact mem_filtration_of_lt hI h'

end polynomial_bifiltration

private theorem mem_polynomial_space_of_mem {L V : Type} [DecidableEq L] {p : ℕ}
    [Fact p.Prime] {dep : L → ℕ} {N : ℝ} {y : V → L → ℤ} {q : uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N}
    (x₀ : BoundedLatticePairs (w_arith.SevenIndexConstraint L V)) (l : List (BoundedLatticePairs (w_arith.SevenIndexConstraint L V)))
    (h0 : q ∈ w_arith.ConstantTuple_1.dual_lattice_submodule p dep N y x₀) (hl : ∀ w ∈ l, q ∈ w_arith.ConstantTuple_1.dual_lattice_submodule p dep N y w) :
    q ∈ w_arith.ConstantTuple_1.dual_lattice_submodule p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..),
      ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

section points
variable {ι κ φ : Type} {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def tower_coordinate_lift (i : Fin s) : WittCoordinateLift p ι (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound ι κ φ (m + 1) s)) :=
  fun l => filtered_polynomial_atlas (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def padic_tower_polynomial : WittCoordinateLift p ι (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound ι κ φ (m + 1) s)) :=
  fun l => filtered_polynomial_atlas (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem indexed_witt_component (i : Fin s) :
    tower_coordinate_lift (κ := κ) (φ := φ) (m := m) p i + indexed_witt_lift_2 (κ := κ) (φ := φ) (n := m + 1) p i =
      padic_tower_polynomial (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, tower_coordinate_lift, padic_tower_polynomial, indexed_witt_lift_2]
  abel

theorem witt_polynomial_coordinate_formula :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (padic_tower_polynomial (κ := κ) (φ := φ) (m := m) (s := s) p) =
      padic_atlas_map (κ := κ) (φ := φ) (s := s) p (m + 1) := by
  refine algHom_ext fun v => ?_
  rw [ev_variable, padic_atlas_map, rename_X]
  change (exists_universal_support_polynomial p (finite_ball_iteration_bound ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl v.1.1)).coeff v.1.2 = _
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk,
    show v.1.2 < finite_ball_iteration_bound ι κ φ (m + 1) s (.inl v.1.1) from v.2, ↓reduceDIte]
  rfl

theorem eval_tower_coordinate (i : Fin s) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (tower_coordinate_lift (κ := κ) (φ := φ) (m := m) p i) =
      coordinate_polynomial_atlas (κ := κ) (φ := φ) p i := by
  refine algHom_ext fun v => ?_
  rw [ev_variable, coordinate_polynomial_atlas, rename_X]
  change (exists_universal_support_polynomial p (finite_ball_iteration_bound ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
    (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk,
    show v.1.2 < finite_ball_iteration_bound ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2,
    ↓reduceDIte]
  rfl

private theorem eval_tower_indicator [Finite (PrimeFamilyCompatibility ι κ φ s)] (T : Finset (PrimeFamilyCompatibility ι κ φ s))
    (t : PrimeFamilyCompatibility ι κ φ s) (ht : finite_ball_iteration_bound ι κ φ (m + 1) s t = m + 1) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (finite_ball_iteration_bound ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) T)
      (if t ∈ T then 1 else 0) m (filtered_polynomial_atlas (κ := κ) (φ := φ) (n := m + 1) p t) :=
  have := Fintype.ofFinite (PrimeFamilyCompatibility ι κ φ s)
  (witt_coeff_universal_support T t m).ideal_morphism_transport (by rw [ht, Nat.sub_self, pow_zero])

theorem tower_coordinate_witt_condition [Finite (PrimeFamilyCompatibility ι κ φ s)] (T : Finset (PrimeFamilyCompatibility ι κ φ s))
    (i : Fin s) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (finite_ball_iteration_bound ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) T) 1 m
      (indexed_witt_lift_2 (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  have h t (ht : finite_ball_iteration_bound ι κ φ (m + 1) s t = m + 1) :=
    (eval_tower_indicator (p := p) T t ht).mono (MultivariatePolynomial_2.monotone_weight_filtration _) (by split_ifs <;> norm_num)
  witt_coefficient_sub (h _ rfl) (h _ rfl)

variable [Fintype ι] [Fintype κ] [Fintype φ]

theorem component_mem_univ_filtration (i : Fin s) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (finite_ball_iteration_bound ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) Finset.univ) 1 m
      (tower_coordinate_lift (κ := κ) (φ := φ) (m := m) p i l) :=
  (eval_tower_indicator Finset.univ _ rfl).ideal_morphism_transport (by simp)

theorem component_mem_level_filtration {i i' : Fin s} (hi : i' < i) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (finite_ball_iteration_bound ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (level_indices κ i'))
      0 m (tower_coordinate_lift (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : PrimeFamilyCompatibility ι κ φ s) ∉ level_indices κ i' := by
    simp [level_indices, not_le.2 hi]
  exact (eval_tower_indicator (level_indices κ i') _ rfl).ideal_morphism_transport (by simp [h])

theorem indexed_family_filtration (i : Fin s) (y : PrimeFamilyCompatibility ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)])
    (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration (finite_ball_iteration_bound ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (level_indices κ i)
      (integer_witt_lift p _ y)) (-1) m (indexed_witt_lift_2 (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  set R := Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound ι κ φ (m + 1) s)
  set Φ := witt_complexity_filtration (finite_ball_iteration_bound ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (level_indices κ i)
    (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) y)
  have hmem (t : PrimeFamilyCompatibility ι κ φ s) (ht : t ∈ level_indices κ i)
      (hd : finite_ball_iteration_bound ι κ φ (m + 1) s t = m + 1) :
      MultivariatePolynomial_2.witt_coefficient_condition Φ (-1) m (exists_universal_support_polynomial p (finite_ball_iteration_bound ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) t - integer_witt_lift p R y t) := by
    have h := witt_coordinate_difference (dep := finite_ball_iteration_bound ι κ φ (m + 1) s) (K := PrimeLocalAnalysis.padic_matrix_set_transform p)
      (n := m + 1) (level_indices κ i) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) y) t (m := m) (by omega)
    rw [ite_eq_left ht, hd, Nat.sub_self, pow_zero, WittCoordinateLift.map_integer_witt_lift] at h
    exact h
  have hE :
      MultivariatePolynomial_2.witt_coefficient_condition Φ (-1) m (integer_witt_lift p R y (.inl l) - integer_witt_lift p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have ht : WittVector.truncate (m + 1)
        (integer_witt_lift p R y (.inl l) - integer_witt_lift p R y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, witt_lift_truncate_congr (z' := fun _ => y (.inl l)) (hy l), sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have h_loc_3471 := hmem (.inl l) (by simp [level_indices]) rfl
  have h_mem_832 := hmem (.inr (.inr (.inr (.inl (i, l))))) (by simp [level_indices]) rfl
  have key : indexed_witt_lift_2 (κ := κ) (φ := φ) (n := m + 1) p i l =
      (exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl l) - integer_witt_lift p R y (.inl l) -
        (exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inr (.inr (.inr (.inl (i, l))))) -
          integer_witt_lift p R y (.inr (.inr (.inr (.inl (i, l))))))) +
      (integer_witt_lift p R y (.inl l) - integer_witt_lift p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    unfold indexed_witt_lift_2 filtered_polynomial_atlas
    abel
  rw [key]
  exact (witt_coefficient_sub h_loc_3471 h_mem_832).add hE

end points

theorem polynomial_height_criterion_1 : polynomial_lift_condition_3 := by
  intro _ ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A bounded_automorphy_condition ana_102 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have h_linIndep_45 := finite_ball_iteration_bound_le (ι := ι) (κ := κ) (φ := φ) (s := s) hn
  set h_loc_14031 := 2 * real_place_factor_1 k s * N
  set term : Mat_100 (fun _ : ι => m + 1) → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound ι κ φ (m + 1) s) := fun J =>
    coordinate_polynomial_atlas (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) *
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1) (indexed_witt_lift_2 (κ := κ) (φ := φ) (n := m + 1) p i)
        (monomial J 1) with h_loc_5629
  set S := (eventually_distance_bound_of_rationality p (fun _ : ι => m + 1) (PrimeLocalAnalysis.padic_matrix_set_transform p) C).support
  have h_loc_8952 : padic_atlas_map (κ := κ) (φ := φ) (s := s) p (m + 1) C = ∑ J ∈ S, term J := by
    rw [← witt_polynomial_coordinate_formula (κ := κ) (φ := φ) (m := m) (s := s) (p := p),
      ← indexed_witt_component (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      exists_eval_sub_eq_sum _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [eval_tower_coordinate]
  have exists_weighted_homogeneous_monic_relation (J : Mat_100 (fun _ : ι => m + 1)) : term J ∈ weight_filtration_1 p _ _ 1 bounded_automorphy_condition := by
    have hB := witt_filtration_substitution h_linIndep_45 zero_le_one (component_mem_univ_filtration (p := p) i) (derivative_mem_weight_filtration_2 J hC)
    have hH := eval_monomial_mem h_linIndep_45 (tower_coordinate_witt_condition (p := p) Finset.univ i) J 1
    rw [eval_tower_coordinate, univ_coefficient_eq_one] at hB
    rw [univ_coefficient_eq_one] at hH
    exact meb_100 (fun _ => le_rfl) (by simp) (mul_mem_weight_filtration_add_2 hB hH)
  have hoff (J : Mat_100 (fun _ : ι => m + 1)) (blo_104 : finrank_adjoin_le_card_of_galois_labels p 1 J ≤ h_loc_14031) (i' : Fin s) (hi' : i' < i) :
      term J ∈ weight_filtration_1 p _ _ (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (level_indices κ i')) h_loc_14031 := by
    have hB := witt_filtration_substitution h_linIndep_45 le_rfl (component_mem_level_filtration (p := p) hi') (derivative_mem_weight_filtration_2 J hC)
    have hH := eval_monomial_mem h_linIndep_45 (tower_coordinate_witt_condition (p := p) (level_indices κ i') i) J 1
    rw [eval_tower_coordinate] at hB
    exact meb_100 (fun _ => le_rfl) (by simpa using blo_104) (mul_mem_weight_filtration_add_2 hB hH)
  refine ⟨S.filter (fun J => finrank_adjoin_le_card_of_galois_labels p 1 J ≤ h_loc_14031), fun J blo_104 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 blo_104).2
    exact ⟨hJ', exists_weighted_homogeneous_monic_relation J, hoff J hJ'⟩
  have hsplit : padic_atlas_map (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
      ∑ J ∈ S.filter (fun J => finrank_adjoin_le_card_of_galois_labels p 1 J ≤ h_loc_14031), term J * A =
        ∑ J ∈ S.filter (fun J => ¬ finrank_adjoin_le_card_of_galois_labels p 1 J ≤ h_loc_14031), term J * A := by
    rw [h_loc_8952, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not S (fun J => finrank_adjoin_le_card_of_galois_labels p 1 J ≤ h_loc_14031)]
    exact add_sub_cancel_left _ _
  rw [hsplit]
  have exists_ad_nilpotent_eigenvector_of_row_pairings (g : ι → Fin (finite_type_polynomial_complexity_bound ι (m + 1) s k + 1)) :
      ∑ J ∈ S.filter (fun J => ¬ finrank_adjoin_le_card_of_galois_labels p 1 J ≤ h_loc_14031), term J * A ∈
        weight_filtration_submodule (finite_ball_iteration_bound ι κ φ (m + 1) s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (integer_witt_lift p _ (y' (.inr (.inr (i, g)))))
          (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (level_indices κ i)) h_loc_14031 := by
    have hy (l : ι) : y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
        y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
      have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
      simp only [pointed_extension_substitution, le_refl, ↓reduceIte] at h2
      exact h2.trans (hcong (.inr (.inr (i, g))) (.inl l)).symm
    refine Submodule.sum_mem _ fun J blo_104 => ?_
    have hI := adjoint_span_weight_estimate h_linIndep_45 (indexed_family_filtration (p := p) i _ hy)
      (not_le.1 (Finset.mem_filter.1 blo_104).2)
    have e : term J * A = ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => m + 1)
        (indexed_witt_lift_2 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) *
          (coordinate_polynomial_atlas (κ := κ) (φ := φ) p i (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) J C) * A) := by
      simp only [h_loc_5629]
      ring
    rw [e]
    exact mul_mem_weight_filtration_of_left_mem (coefficient_bound_nonneg _) hI _
  refine ⟨Submodule.sum_mem _ fun J _ => mem_weighted_submodule_iff_support.2 fun a ha =>
    (mem_iff_support_weight_le.1 (mul_mem_weight_filtration_add_2 (exists_weighted_homogeneous_monic_relation J) hA) a ha).trans_lt hN, ?_⟩
  exact mem_polynomial_space_of_mem _ _ (exists_ad_nilpotent_eigenvector_of_row_pairings _) fun w hw => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact exists_ad_nilpotent_eigenvector_of_row_pairings g

end ExplicitBounds_1.ArithmeticGrowth
