import P.GrowthBoundPos_M97954
import P.NumberFieldCoordinateConditions_M83790
import P.LocalLogBounds_M67108
import P.RealPlaceFactorEq_M33131
import P.LargeCharacteristicPolynomialBound_M81580

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.FinitePolynomialData
open w_arith w_arith.ConstantTuple_1 ArithmeticGrowth
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial PrimeSumEstimates
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

theorem weighted_sum_le_sum_mul {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ)
    (h : ∀ f ∈ L, 0 ≤ w f ∧ c f ≤ D) :
    (L.map fun f => w f * c f).sum ≤ (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)).2 (h a (by simp)).1)
      (ih fun f hf => h f (List.mem_cons_of_mem a hf))

theorem discrete_growth_bound {r : ℕ → ℝ} {A B : ℝ} {s : ℕ} (hr : ∀ j, 0 ≤ r j) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (step : ∀ i < s, r i ≤ A * ∑ j ∈ Finset.range i, r j + B) :
    ∀ j ≤ s, ∑ j' ∈ Finset.range j, r j' + B ≤ (A + 2) ^ j * B := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h' := step j (by omega)
    have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr j
    have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ A + 2)
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [mul_nonneg hA hB]

section projective_valuation_matrix_condition
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}

theorem witt_lift_evaluation_congr {y y' : ι → ℤ} {T : Finset ι} {x : ℝ} {F : Pol_101 (padic_matrix_set_transform p) dep} (hx : 0 ≤ x)
    (symplectic_phase_eq : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l])
    (hF : F ∈ weight_filtration_submodule dep (padic_matrix_set_transform p) (integer_witt_lift p (padic_matrix_set_transform p) y) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) x) :
    ev (padic_matrix_set_transform p) dep (integer_witt_lift p (padic_matrix_set_transform p) y') F = 0 := by
  have h := eval_derivative_eq_zero.1 (polynomial_atlas_condition_holds_1 p dep y y' T T x symplectic_phase_eq subset_rfl hF) 0
      (by simpa [finrank_adjoin_le_card_of_galois_labels] using hx)
  rwa [degree_zero_1, Module.End.one_apply] at h

theorem perturbed_norm_bound {N e : ℝ} {k : ℕ} {y : V → ι → ℤ} {len : BoundedLatticePairs (SevenIndexConstraint ι V) → BoundedLatticePairs (SevenIndexConstraint ι V) → ℝ}
    (exists_bihomogeneous_coordinates : LocalLogBounds p dep N e k y len) (hN : 0 ≤ N) {z w : V} {T T' : Finset ι} {a c : ℝ}
    (hT : T.Nonempty)
    (sub : T ⊆ T') (hc : a + 2 * e ≤ c) (symplectic_phase_eq : ∀ l ∈ T, y w l ≡ y z l [ZMOD (p : ℤ) ^ dep l]) :
    len (.atom (.t z T' a)) (.atom (.t w T c)) ≤ 1 / k :=
  exists_bihomogeneous_coordinates.upper z w [] T T' a c hT sub fun _ _ h =>
    witt_lift_evaluation_congr (mul_nonneg (by linarith) hN) symplectic_phase_eq (h w List.mem_cons_self)
end projective_valuation_matrix_condition

def analytic_error_weight {ι : Type} {s B : ℕ} (e : ℝ) : FieldPointFunctor ι s B → ℝ
  | .inr (.inl i) => (3 + 2 * ((s : ℝ) - (i : ℕ))) * e
  | _ => 0

theorem analytic_ideal_degree_bound {ι : Type} {s B : ℕ} {e : ℝ} (he : 0 ≤ e) (i : Fin s) :
    3 * e ≤ analytic_error_weight e (.inr (.inl i) : FieldPointFunctor ι s B) ∧
        analytic_error_weight e (.inr (.inl i) : FieldPointFunctor ι s B) ≤
        (3 + 2 * s) * e := by
  have h₁ : ((i : ℕ) : ℝ) ≤ s := Nat.cast_le.2 i.2.le
  have h₂ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) he, mul_le_mul_of_nonneg_right (by linarith) he⟩

variable [Pol_100] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ}
  [Fact p.Prime]
  {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {N e : ℝ}
  {y' : FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k) → PrimeFamilyCompatibility ι κ φ s → ℤ}
  {len : BoundedLatticePairs (SevenIndexConstraint (PrimeFamilyCompatibility ι κ φ s) (FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k))) →
      BoundedLatticePairs (SevenIndexConstraint (PrimeFamilyCompatibility ι κ φ s) (FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k))) → ℝ}

theorem polynomial_counting_scale_bound (span : number_field_polynomial_property) (hL : RelationCountingBound ι κ φ n s k) (hk : 1 ≤ k) (hn : 0 < n)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : Pol_100.sz k < p) (hN : 0 < N) (hy : integer_array_compatible p n y'
        (pointed_extension_substitution (s := s) (k := k) n z ρ u)) (he : 0 ≤ e)
    (exists_bihomogeneous_coordinates : LocalLogBounds p (finite_ball_iteration_bound ι κ φ n s) N e (Pol_100.sz k) y' len) (i : Fin s) {a : ℝ}
    (ha : a + 5 * e ≤ real_place_factor_1 k s) :
    len (.atom (.t (.inr (.inl i)) (level_indices κ i) a)) (coordinate_lattice_pairs κ n i) ≤
        1 / (Pol_100.sz k : ℕ) := by
  have hθ := hL.pos
  have h_le_5931 := PolynomialCoefficients.growth_factor_le_one (s := s) hk
  have dep : ∀ l, finite_ball_iteration_bound ι κ φ n s l ≤ n := fun l => by unfold finite_ball_iteration_bound; split <;> omega
  obtain ⟨ws, hws, mem⟩ : ∃ ws, (coordinate_lattice_pairs κ n i :
      BoundedLatticePairs (SevenIndexConstraint (PrimeFamilyCompatibility ι κ φ s) (FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k)))) =
      seven_index_lattice_pairs (.inr (.inr (i, fun _ => 0))) ws (level_indices κ i) (2 * real_place_factor_1 k s) ∧ ∀ g,
          .inr (.inr (i, bounded_complexity_index g)) ∈ ws := by
    classical
    refine ⟨(Finset.univ : Finset (ι → Fin (finite_type_polynomial_complexity_bound ι n s k + 1))).toList.map fun g =>
        .inr (.inr (i, bounded_complexity_index g)), ?_,
      fun g => List.mem_map.2 ⟨g, by simp, rfl⟩⟩
    unfold coordinate_lattice_pairs seven_index_lattice_pairs
    rw [List.map_map]
    rfl
  rw [hws]
  refine exists_bihomogeneous_coordinates.upper _ _ ws _ _ a _ ⟨_, PolynomialCoefficients.terminal_index_mem i⟩ subset_rfl fun q hq hind => ?_
  have hx : (1 + 3 * e) * real_place_factor_1 k s ≤ 2 * real_place_factor_1 k s - a - 2 * e := by nlinarith
  generalize 2 * real_place_factor_1 k s - a - 2 * e = x at hx hind
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hM : ((k : ℕ) : ℝ) * ((1 + 3 * e) * N) ≤ ((monomial_count_bound k s : ℕ) : ℝ) * (x * N) := by
    have h0 : (k : ℝ) / real_place_factor_1 k s ≤ monomial_count_bound k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    calc (k : ℝ) * ((1 + 3 * e) * N) ≤ monomial_count_bound k s * real_place_factor_1 k s * ((1 + 3 * e) * N) :=
          mul_le_mul_of_nonneg_right h0 (by positivity)
      _ = monomial_count_bound k s * ((1 + 3 * e) * real_place_factor_1 k s * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx hN.le) (Nat.cast_nonneg _)
  have exists_weighted_homogeneous_monic_relation : ∀ l, (level_polynomial_substitution (Fintype.equivFin ι) ρ u i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
    · simp only [level_polynomial_substitution, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · exact (totalDegree_rename_le _ _).trans (hu j j.2 f)
    · simp only [level_polynomial_substitution]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [level_polynomial_substitution]
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤
      Pol_100.eq_zero_of_grid_vanishing (Fintype.card ι) n (monomial_count_bound k s)) →
      q ∈ weight_filtration_submodule (finite_ball_iteration_bound ι κ φ n s) (padic_matrix_set_transform p) (integer_witt_lift p (padic_matrix_set_transform p) fun l =>
          eval ω (level_polynomial_substitution (Fintype.equivFin ι) ρ u i l))
        (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (level_indices κ i)) (0 + x * N) := by
    intro ω hω
    let g₀ : ι → Fin (finite_type_polynomial_complexity_bound ι n s k + 1) := fun m =>
      ⟨(ω (Fintype.equivFin ι m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k + 1) := bounded_complexity_index g₀
    have hg : ∀ m, (g m : ℤ) = ω (Fintype.equivFin ι m) := fun m => Int.toNat_of_nonneg (hω _).1
    have h_loc_10146 : ω = fun a => (g ((Fintype.equivFin ι).symm a) : ℤ) := by
      funext a
      rw [hg, Equiv.apply_symm_apply]
    have exi_115 : ∀ l, eval ω (level_polynomial_substitution (Fintype.equivFin ι) ρ u i l) =
        pointed_extension_substitution (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l := by
      intro l
      rw [pointed_substitution_fin, h_loc_10146]
      exact eval_level_substitution (Fintype.equivFin ι) ρ u i (fun m => (g m : ℤ)) l
    rw [zero_add]
    refine polynomial_atlas_condition_holds_1 p (finite_ball_iteration_bound ι κ φ n s) (y' (.inr (.inr (i, g)))) _ (level_indices κ i)
        (level_indices κ i) (x * N)
        (fun l _ => ?_) subset_rfl
      (hind _ (List.mem_cons_of_mem _ (mem g₀)))
    show y' (.inr (.inr (i, g))) l ≡ eval ω (level_polynomial_substitution (Fintype.equivFin ι) ρ u i l)
        [ZMOD (p : ℤ) ^ finite_ball_iteration_bound ι κ φ n s l]
    rw [exi_115]
    exact (hy _ l).of_dvd (pow_dvd_pow _ (dep l))
  have key := span (Fintype.card ι) n (monomial_count_bound k s) p (lt_trans hL.eq_zero_of_grid_vanishing hp) (padic_matrix_set_transform p)
      (PrimeFamilyCompatibility ι κ φ s)
      (finite_ball_iteration_bound ι κ φ n s)
    (level_polynomial_substitution (Fintype.equivFin ι) ρ u i) k (level_indices κ i) ((1 + 3 * e) * N) (x * N) 0 q dep exists_weighted_homogeneous_monic_relation
        (mul_pos hx0 hN) hM
    (mem_iff_support_weight_le.2 fun a ha => (mem_weighted_submodule_iff_support.1 hq a ha).le) hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine witt_lift_evaluation_congr le_rfl (fun l _ => ?_) key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (level_polynomial_substitution (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ finite_ball_iteration_bound ι κ φ n s l]
  rw [eval_level_substitution]
  exact ((auxiliary_eval_congruent_substitution (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd
      (pow_dvd_pow _ (dep l))

theorem small_degree_prime_bound (span : number_field_polynomial_property) (hL : RelationCountingBound ι κ φ n s k) (hk : 1 ≤ k) (hn : 0 < n)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : Pol_100.sz k < p) (hN : 0 < N) (hy : integer_array_compatible p n y'
        (pointed_extension_substitution (s := s) (k := k) n z ρ u)) (he : 0 ≤ e)
    (field_tower_derivation_property_of_uniformity : (2 * s + 8) * e ≤ real_place_factor_1 k s) (extend_index_unit :
        (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / real_place_factor_1 k s) ≤ Pol_100.sz k)
    (exists_bihomogeneous_coordinates : LocalLogBounds p (finite_ball_iteration_bound ι κ φ n s) N e (Pol_100.sz k) y' len) {x : indexed_polynomial_data ι φ s k}
    {dp : FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k) → PrimeFamilyCompatibility ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (factorial_smul_divided_power : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f)
    (weight_difference_bound : indexed_direction_condition x dq)
    (hR : lattice_pair_length_condition (finite_variables_of_polynomial ι κ φ n s k x) (analytic_error_weight e) len dp (2 * e) (1 / (Pol_100.sz k : ℕ)))
    (i : Fin s) :
    len (.atom (.t (.inr (.inl i)) (level_indices κ i)
        (analytic_error_weight e (.inr (.inl i) : FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k)))))
        (indexed_lattice_pair_1 κ n x i) < 1 := by
  have hθ := hL.pos
  have shifted_commutator_sandwich_eq_zero : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo_118 : (0 : ℝ) < Pol_100.sz k := by
    exact_mod_cast (show 0 < Pol_100.sz k by have := Pol_100.exi_138 k; omega)
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (Pol_100.sz k : ℕ) := ⟨_, rfl⟩
  have eta_pos : 0 < η := hη ▸ one_div_pos.2 hlo_118
  let S : Fin s → BoundedLatticePairs (SevenIndexConstraint (PrimeFamilyCompatibility ι κ φ s) (FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k))) := fun i =>
    .atom (.t (.inr (.inl i)) (level_indices κ i)
        (analytic_error_weight e (.inr (.inl i) : FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k))))
  have top : ∀ i : Fin s, analytic_error_weight e (.inr (.inl i) :
      FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k)) + 5 * e ≤
      real_place_factor_1 k s :=
      fun i => by
    linarith [(analytic_ideal_degree_bound (ι := ι) (B := ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k) he i).2]
  let r : ℕ → ℝ := fun j => if h : j < s then len (S ⟨j, h⟩) (indexed_lattice_pair_1 κ n x ⟨j, h⟩) + η else 0
  have hrj : ∀ i : Fin s, r i = len (S i) (indexed_lattice_pair_1 κ n x i) + η := fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact add_nonneg (exists_bihomogeneous_coordinates.nonneg _ _) eta_pos.le
    · exact le_rfl
  have h_loc_6240 : ∀ i : Fin s, len (S i) (bounded_parameter_pairs κ n) ≤ η := fun i => hη ▸
    perturbed_norm_bound exists_bihomogeneous_coordinates hN.le ⟨_, PolynomialCoefficients.prime_compatibility_mem⟩ (base_indices_subset_level_indices i) (by linarith [top i])
      fun l hl => pointed_extension_preserves_relation hn hy (pointed_substitution_apply z ρ u i l hl)
  have analytic_condition_12 : ∀ i j : Fin s, j < i → len (S i) (S j) ≤ η := fun i j h => by
    rw [hη]
    refine perturbed_norm_bound exists_bihomogeneous_coordinates hN.le ⟨_, PolynomialCoefficients.terminal_index_mem j⟩ (level_indices_mono h.le) ?_
      fun l hl => pointed_extension_preserves_relation hn hy (pointed_substitution_of_le z ρ u h.le l hl)
    have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast (show (j : ℕ) + 1 ≤ i from h)
    show (3 + 2 * ((s : ℝ) - (i : ℕ))) * e + 2 * e ≤ (3 + 2 * ((s : ℝ) - (j : ℕ))) * e
    nlinarith
  have h_loc_22808 : ∀ i : Fin s, len (S i) (coordinate_lattice_pairs κ n i) ≤ η := fun i => hη ▸
    polynomial_counting_scale_bound span hL hk hn hρ hu hp hN hy he exists_bihomogeneous_coordinates i (top i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i → len (S i) (iterated_lattice_inf_1 κ n x j) ≤ ∑ j' ∈ Finset.range j,
      r j' + η := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add]
      exact h_loc_6240 i
    | succ j ih =>
      intro hj
      have hjs : j < s := lt_of_le_of_lt (Nat.le_of_succ_le hj) i.2
      rw [iterated_lattice_inf_1, dif_pos hjs, Finset.sum_range_succ]
      refine (exists_bihomogeneous_coordinates.inf_le _ _ _).trans ?_
      have h₁ := exists_bihomogeneous_coordinates.triangle (S i) (S ⟨j, hjs⟩) (indexed_lattice_pair_1 κ n x ⟨j, hjs⟩)
      have h₂ := analytic_condition_12 i ⟨j, hjs⟩ hj
      have h₃ : r j = _ := hrj ⟨j, hjs⟩
      have h₄ := ih (by omega)
      change _ + len (S i) (indexed_lattice_pair_1 κ n x ⟨j, hjs⟩) ≤ _
      linarith
  have exists_square_parameter_configuration : ∀ i : Fin s, r i ≤ 8 * (k : ℝ) ^ 4 * ∑ j ∈ Finset.range i,
      r j + (32 * k ^ 4 + 1 + 1 / real_place_factor_1 k s) * η := by
    intro i
    rw [hrj i]
    have h_le_4991 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : len (S i) (iterated_lattice_inf_1 κ n x i ⊓ coordinate_lattice_pairs κ n i ⊓ bounded_parameter_pairs κ n) ≤
        ∑ j ∈ Finset.range i,
        r j + 3 * η := by
      linarith [exists_bihomogeneous_coordinates.inf_le (S i) (iterated_lattice_inf_1 κ n x i ⊓ coordinate_lattice_pairs κ n i) (bounded_parameter_pairs κ n),
          exists_bihomogeneous_coordinates.inf_le (S i) (iterated_lattice_inf_1 κ n x i) (coordinate_lattice_pairs κ n i),
        h_loc_6240 i, h_loc_22808 i, hpre i i le_rfl]
    have h_loc_24386 := exists_bihomogeneous_coordinates.nonneg (S i) (indexed_lattice_pair_1 κ n x i)
    have hsum : ((polynomial_point_functor κ n x i (iterated_lattice_inf_1 κ n x i)).pl.map fun f =>
        dp (polynomial_point_functor κ n x i (iterated_lattice_inf_1 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * polynomial_family_evaluation_bound_1 k s (i + 1) (x.2.2.1 i f) := by
      simp only [polynomial_point_functor, List.map_map, Function.comp_def, factorial_smul_divided_power]
      exact sum_filtered_list_eq_finset_sum _ _
    have h_loc_17530 := (hR _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)).trans (add_le_add
      (weighted_sum_le_sum_mul _ _ _ (∑ j ∈ Finset.range i, r j + 3 * η + η) fun f hf => by
        obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
        refine ⟨mul_nonneg ((weight_difference_bound.1 i f₀ (List.mem_filter.1 hf₀).2).trans_eq (factorial_smul_divided_power i f₀).symm)
            (le_max_left _ _),
          add_le_add hD ?_⟩
        rw [hη]
        exact perturbed_norm_bound exists_bihomogeneous_coordinates hN.le (Finset.singleton_nonempty _)
          (Finset.singleton_subset_iff.2 (inr_inr_inl_mem_level_indices i i f₀)) 
          ((add_le_add le_rfl (by linarith : 2 * e ≤ 5 * e)).trans (top i))
          fun l _ => Int.ModEq.refl _) hη.ge)
    erw [hsum] at h_loc_17530
    change (_ - weighted_degree_scale k s (i + 1) (indexed_coordinate_weight x i) - 2 * e) * len (S i)
        (indexed_lattice_pair_1 κ n x i) ≤ _ at h_loc_17530
    have h_loc_3796 := weight_difference_bound.2.1 i
    have h_loc_7884 := weight_difference_bound.2.2 i
    have hc1 : polynomial_weight_1 k s 1 * degree_constant_3 k = 20 * (k : ℝ) ^ 2 * real_place_factor_1 k s := by
      unfold real_place_factor_1; field_simp
    have hc : 20 * real_place_factor_1 k s ≤ polynomial_weight_1 k s (i + 1) * degree_constant_3 k :=
      calc 20 * real_place_factor_1 k s ≤ 20 * (k : ℝ) ^ 2 * real_place_factor_1 k s :=
            mul_le_mul_of_nonneg_right (by nlinarith) hθ.le
        _ ≤ _ := hc1 ▸ mul_le_mul_of_nonneg_right (polynomial_weight_one_le hk (by omega)) (degree_constant_nonneg k)
    have h_le_8537 : polynomial_weight_1 k s (i + 1) * (k : ℝ) ^ 2 / 3 =
        polynomial_weight_1 k s (i + 1) * degree_constant_3 k / 2 * (8 * k ^ 4) := by
      unfold degree_constant_3; field_simp; ring
    rw [h_le_8537] at h_loc_7884
    generalize ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * polynomial_family_evaluation_bound_1 k s (i + 1) (x.2.2.1 i f) = S₀
      at h_loc_17530 h_loc_3796 h_loc_7884
    generalize len (S i) (indexed_lattice_pair_1 κ n x i) = X at h_loc_17530 h_loc_24386
    generalize ∑ j ∈ Finset.range i, r j = WeightedIrreducibilityBounds at h_loc_17530 h_le_4991
    generalize polynomial_weight_1 k s (i + 1) * degree_constant_3 k = c at hc h_loc_3796 h_loc_7884
    have h₁ : c / 2 * X ≤ (S₀ - weighted_degree_scale k s (i + 1) (indexed_coordinate_weight x i) - 2 * e) * X :=
      mul_le_mul_of_nonneg_right (by nlinarith) h_loc_24386
    have h₂ : S₀ * (WeightedIrreducibilityBounds + 3 * η + η) ≤ c / 2 * (8 * k ^ 4) * (WeightedIrreducibilityBounds + 3 * η + η) :=
      mul_le_mul_of_nonneg_right h_loc_7884 (by linarith)
    have h₃ : η ≤ c / 2 * (1 / real_place_factor_1 k s * η) := by
      rw [← mul_assoc, mul_one_div]
      exact le_mul_of_one_le_left eta_pos.le ((one_le_div hθ).2 (by linarith))
    have h₄ : X ≤ 8 * k ^ 4 * (WeightedIrreducibilityBounds + 3 * η + η) + 1 / real_place_factor_1 k s * η :=
      le_of_mul_le_mul_left (a := c / 2) (by rw [mul_add, ← mul_assoc]; linarith) (by linarith)
    linarith
  have hB : 0 < (32 * (k : ℝ) ^ 4 + 1 + 1 / real_place_factor_1 k s) * η := by positivity
  have exists_iterate_stable_prime_subset := discrete_growth_bound hr0 (by positivity) hB.le (fun j hj => exists_square_parameter_configuration ⟨j, hj⟩) s le_rfl
  have one := Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_range.2 i.2)
  have last : (8 * (k : ℝ) ^ 4 + 2) ^ s * ((32 * k ^ 4 + 1 + 1 / real_place_factor_1 k s) * η) ≤ 1 := by
    rw [← mul_assoc, hη, mul_one_div, div_le_one hlo_118]
    exact extend_index_unit
  have := hrj i
  change len (S i) (indexed_lattice_pair_1 κ n x i) < 1
  linarith

end ExplicitBounds_1.FinitePolynomialData
