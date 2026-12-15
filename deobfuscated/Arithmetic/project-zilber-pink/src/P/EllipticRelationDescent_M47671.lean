import Mathlib
import P.ThetaDivisionTowerConstant_M61274

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.C

namespace WeierstrassPolynomials

theorem exists_bounded_algebraic_correspondence (blo_104 : EllipticFunctionArithmetic.J.polynomial_matrix_condition_4) {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : diagonal_off_diagonal_coordinate_condition x i k) :
    ∃ N : ℕ, Bou_100 N x i k := by
  unfold diagonal_off_diagonal_coordinate_condition at h
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl] at h
    obtain ⟨N, hN, hm⟩ := (blo_104 _).1 h
    exact ⟨N, hm, fun _ => hN⟩
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h.2
    exact ⟨N, hN, fun h' => (hik h').elim⟩

theorem polynomial_locus_mono {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (i k i' k' : Fin n) {X Y : ℝ} (h : X ≤ Y) :
    bounded_coordinate_locus p i k i' k' X ⊆ bounded_coordinate_locus p i k i' k' Y := by
  rintro x ⟨hx, N, N', h1, h2, r1, r2⟩
  exact ⟨hx, N, N', h1.trans h, h2.trans h, r1, r2⟩

theorem zero_locus_correspondence_transfer (hG : EllipticFunctionArithmetic.G.intermediate_field_bound_predicate) {L : Type} [Field L] [Algebra L ℂ] {K : Type} [Field K]
    [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ complex_zero_locus_of_ideal p, (fun a => σ (x a)) ∈ complex_zero_locus_of_ideal p) (σ : ℂ →ₐ[L] ℂ) {X : ℝ}
    {x : Fin n → ℂ} (hx : x ∈ bounded_coordinate_locus p i k i' k' X) :
    (fun a => σ (x a)) ∈ bounded_coordinate_locus p i k i' k' X := by
  obtain ⟨hV, N, N', h1, h2, r1, r2⟩ := hx
  exact ⟨hσ σ x hV, N, N', h1, h2, ⟨hG σ.toRingHom N _ _ r1.1, r1.2⟩,
    ⟨hG σ.toRingHom N' _ _ r2.1, r2.2⟩⟩

theorem galois_invariant_zero_locus (integral_finset : exists_dvd_of_box_dimension) (hG : EllipticFunctionArithmetic.G.intermediate_field_bound_predicate) {L : Type} [Field L] [Algebra L ℂ] {K : Type}
    [Field K] [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ complex_zero_locus_of_ideal p, (fun a => σ (x a)) ∈ complex_zero_locus_of_ideal p) {X : ℝ}
    (hfin : (bounded_coordinate_locus p i k i' k' X).Finite) {x : Fin n → ℂ} (hx : x ∈ bounded_coordinate_locus p i k i' k' X)
    (a : Fin n) : IsAlgebraic L (x a) := by
  by_contra trace_bound_of_entry_bounds
  choose σ h_loc_16077 using fun m : ℤ => integral_finset L (x a) trace_bound_of_entry_bounds m
  refine (Set.infinite_of_injective_forall_mem (f := fun m : ℤ => fun b => σ m (x b)) ?_
    (fun m => zero_locus_correspondence_transfer hG hσ (σ m) hx)) hfin
  intro m m' h
  have h1 := congrFun h a
  simp only [h_loc_16077] at h1
  exact_mod_cast add_left_cancel h1

theorem elliptic_relation_descent (hne_106 : period_function_space) (hG : EllipticFunctionArithmetic.G.intermediate_field_bound_predicate) {L : Type} [Field L] [CharZero L] [Algebra L ℂ] {K : Type}
    [Field K] [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ complex_zero_locus_of_ideal p, (fun a => σ (x a)) ∈ complex_zero_locus_of_ideal p) {X : ℝ}
    (hfin : (bounded_coordinate_locus p i k i' k' X).Finite) {x : Fin n → ℂ} (hx : x ∈ bounded_coordinate_locus p i k i' k' X)
    [FiniteDimensional L (IntermediateField.adjoin L (Set.range x))] :
    Module.finrank L (IntermediateField.adjoin L (Set.range x)) ≤
      (bounded_coordinate_locus p i k i' k' X).ncard := by
  set F := IntermediateField.adjoin L (Set.range x) with hF
  haveI : Algebra.IsAlgebraic L F := Algebra.IsAlgebraic.of_finite L F
  haveI := hfin.to_subtype
  have hmem : ∀ a, x a ∈ F := fun a => IntermediateField.subset_adjoin L _ ⟨a, rfl⟩
  let φ : (F →ₐ[L] ℂ) → bounded_coordinate_locus p i k i' k' X := fun ι => ⟨fun a => ι ⟨x a, hmem a⟩, by
      obtain ⟨σ, h_loc_14797⟩ := hne_106.1 L F F.val ι
      have he : (fun a => ι ⟨x a, hmem a⟩) = fun a => σ (x a) := by
        funext a
        rw [← h_loc_14797]
        rfl
      rw [he]
      exact zero_locus_correspondence_transfer hG hσ σ hx⟩
  have hinj : Function.Injective φ := by
    intro ι ι' h
    apply IntermediateField.adjoin_algHom_ext
    rintro y ⟨a, rfl⟩
    exact congrFun (congrArg Subtype.val h) a
  rw [← AlgHom.card L F ℂ, Fintype.card_eq_nat_card, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective φ hinj

set_option synthInstance.maxHeartbeats 200000 in
theorem finite_conjugates_of_integral_tuple {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (F : IntermediateField K0 ℂ) [FiniteDimensional K0 F] (y : ℂ) (hy : y ∈ F) :
    IsAlgebraic E y ∧ (minpoly E y).natDegree ≤ Module.finrank E K0 * Module.finrank K0 F := by
  haveI : IsScalarTower E F ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional E F := Module.Finite.trans K0 F
  have h1 : (minpoly E (⟨y, hy⟩ : F)).natDegree ≤ Module.finrank E F := minpoly.natDegree_le _
  have h2 : minpoly E (⟨y, hy⟩ : F) = minpoly E y :=
    (minpoly.algebraMap_eq (algebraMap F ℂ).injective _).symm
  rw [Module.finrank_mul_finrank E K0 F]
  refine ⟨?_, h2 ▸ h1⟩
  have hi : IsIntegral E (⟨y, hy⟩ : F) := IsIntegral.of_finite E _
  exact (hi.map (IsScalarTower.toAlgHom E F ℂ)).isAlgebraic

theorem bounded_degree_non_cm_reduction {r : ℕ} {t : Fin r → ℂ} {c κ : ℝ} {m : ℕ}
    (h1 : ∀ (x y : ℂ) (N : ℕ), IsAlgebraic (NoetherianSetSystem t) x → IsAlgebraic (NoetherianSetSystem t) y →
      (minpoly (NoetherianSetSystem t) x).natDegree ≤ m → (minpoly (NoetherianSetSystem t) y).natDegree ≤ m →
        ¬ IsCM_1 x → complex_polynomial_relation N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ))
    (h2 : ∀ x : ℂ, IsAlgebraic (NoetherianSetSystem t) x → (minpoly (NoetherianSetSystem t) x).natDegree ≤ m → IsCM_1 x →
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ complex_polynomial_relation N x x)
    {n : ℕ} {x : Fin n → ℂ}
    (exists_weighted_homogeneous_monic_relation : ∀ a, IsAlgebraic (NoetherianSetSystem t) (x a) ∧ (minpoly (NoetherianSetSystem t) (x a)).natDegree ≤ m)
    {i k : Fin n} (h : diagonal_off_diagonal_coordinate_condition x i k) : ∃ N : ℕ, (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ Bou_100 N x i k := by
  unfold diagonal_off_diagonal_coordinate_condition at h
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl] at h
    obtain ⟨N, hN2, h_le_6503, hm⟩ := h2 _ (exists_weighted_homogeneous_monic_relation i).1 (exists_weighted_homogeneous_monic_relation i).2 h
    exact ⟨N, h_le_6503, hm, fun _ => hN2⟩
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h.2
    exact ⟨N, h1 _ _ N (exists_weighted_homogeneous_monic_relation i).1 (exists_weighted_homogeneous_monic_relation k).1 (exists_weighted_homogeneous_monic_relation i).2 (exists_weighted_homogeneous_monic_relation k).2 h.1 hN, hN,
      fun h' => (hik h').elim⟩

theorem app_100 {C0 c c0 κ d : ℝ} (hκ : 1 ≤ κ) (hc : 1 ≤ c) (hc0 : 1 ≤ c0) (hd : 1 ≤ d)
    (h : d ≤ C0 * (c * (c0 * d) ^ (2 * κ)) ^ (1 / (4 * κ))) :
    d ≤ (C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ)) ^ 2 := by
  have h_loc_8506 : 0 < κ := by linarith
  have e1 : (c * (c0 * d) ^ (2 * κ)) ^ (1 / (4 * κ)) =
      c ^ (1 / (4 * κ)) * (c0 ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ)) := by
    rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by positivity),
      show 2 * κ * (1 / (4 * κ)) = (1 / 2 : ℝ) by field_simp; ring,
      Real.mul_rpow (by linarith) (by linarith)]
  rw [e1] at h
  have hs : (d ^ (1 / 2 : ℝ)) ^ 2 = d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hs0 : 0 < d ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h' : (d ^ (1 / 2 : ℝ)) ^ 2 ≤ (C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ)) * d ^ (1 / 2 : ℝ) := by
    rw [hs]
    calc d ≤ _ := h
      _ = _ := by ring
  have h3 : d ^ (1 / 2 : ℝ) ≤ C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ) := by nlinarith
  rw [← hs]
  exact pow_le_pow_left₀ hs0.le h3 2

end WeierstrassPolynomials

open WeierstrassPolynomials in
theorem bounded_hypersurface_of_field_conditions (integral_finset : exists_dvd_of_box_dimension) (hne_106 : period_function_space) (hG : EllipticFunctionArithmetic.G.intermediate_field_bound_predicate) (blo_104 : EllipticFunctionArithmetic.J.polynomial_matrix_condition_4) (h_arg_5587 : differential_field_condition_15)
    (hL : cm_self_relation_level_bound) (hT : phase_representation_condition) : bounded_hypersurface_condition_2 := by
  intro A B hA hU K _ _ _ n p hp hdim i k i' k' eva_108 h_le_7064
  obtain ⟨r, t, ht, K0, hK0, hσ⟩ := hT K n p
  obtain ⟨κ, hκ, h_loc_14464⟩ := hL B
  obtain ⟨c, hc, hLc⟩ := h_loc_14464 A hA hU
  have h_loc_8506 : 0 < κ := by linarith
  obtain ⟨C0, analytic_geometry⟩ := h_arg_5587 K n p hp hdim i k i' k' eva_108 h_le_7064 (1 / (4 * κ)) (by positivity)
  have hc0 : 1 ≤ Module.finrank (NoetherianSetSystem t) K0 := Module.finrank_pos
  haveI : CharZero K0 := RingHom.charZero (algebraMap K0 ℂ)
  refine (analytic_geometry (max 1 (c * ((Module.finrank (NoetherianSetSystem t) K0 : ℝ) *
      (C0 * c ^ (1 / (4 * κ)) * (Module.finrank (NoetherianSetSystem t) K0 : ℝ) ^ (1 / 2 : ℝ)) ^ 2) ^ (2 * κ)))
      (le_max_left _ _)).1.subset ?_
  rintro x ⟨hx, h1, h2⟩
  obtain ⟨N, r1⟩ := exists_bounded_algebraic_correspondence blo_104 h1
  obtain ⟨N', r2⟩ := exists_bounded_algebraic_correspondence blo_104 h2
  have hx0 : x ∈ bounded_coordinate_locus p i k i' k' (max 1 (max (N : ℝ) N')) :=
    ⟨hx, N, N', (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _), r1, r2⟩
  have halg : ∀ a, IsAlgebraic K0 (x a) :=
    galois_invariant_zero_locus integral_finset hG hσ (analytic_geometry _ (le_max_left _ _)).1 hx0
  haveI h_diff_80 : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range x)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro y ⟨a, rfl⟩; exact (halg a).isIntegral)
  have hd : 1 ≤ Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)) :=
    Module.finrank_pos
  have exists_weighted_homogeneous_monic_relation := fun a => finite_conjugates_of_integral_tuple K0 (IntermediateField.adjoin K0 (Set.range x)) (x a)
    (IntermediateField.subset_adjoin K0 _ ⟨a, rfl⟩)
  obtain ⟨coefficient_norm_4, hL2⟩ := hLc r t ht (Module.finrank (NoetherianSetSystem t) K0 *
    Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)))
  obtain ⟨M, hM, s1⟩ := bounded_degree_non_cm_reduction coefficient_norm_4 hL2 exists_weighted_homogeneous_monic_relation h1
  obtain ⟨M', hM', s2⟩ := bounded_degree_non_cm_reduction coefficient_norm_4 hL2 exists_weighted_homogeneous_monic_relation h2
  set c0 := Module.finrank (NoetherianSetSystem t) K0 with h_arg_4609
  set d := Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)) with h_arg_3825
  have hcd : (1 : ℝ) ≤ ((c0 * d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have h_le_1252 : 1 ≤ c * ((c0 * d : ℕ) : ℝ) ^ (2 * κ) :=
    one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow hcd (by linarith))
  have hxd : x ∈ bounded_coordinate_locus p i k i' k' (c * ((c0 * d : ℕ) : ℝ) ^ (2 * κ)) :=
    ⟨hx, M, M', hM, hM', s1, s2⟩
  have hcard := elliptic_relation_descent hne_106 hG hσ (analytic_geometry _ h_le_1252).1 hxd
  have hb : (d : ℝ) ≤ C0 * (c * ((c0 : ℝ) * d) ^ (2 * κ)) ^ (1 / (4 * κ)) := by
    have h3 := (Nat.cast_le.2 hcard).trans (analytic_geometry _ h_le_1252).2
    rwa [Nat.cast_mul] at h3
  have h_loc_20489 := app_100 hκ hc (by exact_mod_cast hc0) (by exact_mod_cast hd) hb
  refine polynomial_locus_mono p i k i' k' ?_ hxd
  refine le_trans ?_ (le_max_right _ _)
  push_cast
  gcongr

theorem integral_intermediate_field_condition_3 : bounded_hypersurface_of_phase_representation := fun integral_finset hne_106 hG blo_104 h_arg_5587 hL hT =>
  bounded_hypersurface_of_field_conditions integral_finset hne_106 hG blo_104 h_arg_5587 hL hT

end EllipticFunctionArithmetic.C
