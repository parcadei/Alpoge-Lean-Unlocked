import P.CardCommonZerosLeOfNotDvd_M61888
import P.MemIffSupportWeightLe_M28137

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

variable [Pol_100]

section lists

theorem sum_map_mul_constant {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]

theorem sum_filter_eq_sum_ite_1 {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem sum_filtered_list_eq_finset_sum {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [sum_filter_eq_sum_ite_1, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section tangent_finrank_eq_trdeg_of_adjoin_eq_top
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ℤ}

theorem comparison_cost_nonneg (h1 : exists_dvd_of_box_dimension) (x x' : BoundedLatticePairs (SevenIndexConstraint ι V)) : 0 ≤ bounded_complexity_of_uniform_implication p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1

theorem complexity_eq_zero_of_submodule_le (h1 : exists_dvd_of_box_dimension) {x x' : BoundedLatticePairs (SevenIndexConstraint ι V)} (h : dual_lattice_submodule p dep N y x' ≤ dual_lattice_submodule p dep N y x) :
    bounded_complexity_of_uniform_implication p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h

theorem lattice_complexity_triangle (h1 : exists_dvd_of_box_dimension) (x x' x'' : BoundedLatticePairs (SevenIndexConstraint ι V)) :
    bounded_complexity_of_uniform_implication p dep N y x x'' ≤ bounded_complexity_of_uniform_implication p dep N y x x' + bounded_complexity_of_uniform_implication p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1

theorem comparison_cost_inf_le_add (h1 : exists_dvd_of_box_dimension) (x x' x'' : BoundedLatticePairs (SevenIndexConstraint ι V)) :
    bounded_complexity_of_uniform_implication p dep N y x (x' ⊓ x'') ≤ bounded_complexity_of_uniform_implication p dep N y x x' + bounded_complexity_of_uniform_implication p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1

theorem dual_atom_mono (h1f : integer_witt_filtration_le_of_congr) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l ≡ y w l [ZMOD (p : ℤ) ^ dep l]) :
    dual_lattice_submodule p dep N y (.atom (.t v T θ)) ≤ dual_lattice_submodule p dep N y (.atom (.t w T' θ)) := by
  show (weight_filtration_submodule dep _ (integer_witt_lift p _ (y v)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ * N)).comap (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype ≤
    (weight_filtration_submodule dep _ (integer_witt_lift p _ (y w)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T') (θ * N)).comap (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype
  exact Submodule.comap_mono (h1f p dep (y v) (y w) T T' (θ * N) hc hT)

theorem dual_lattice_fold_le {x₀ b : BoundedLatticePairs (SevenIndexConstraint ι V)} {l : List (BoundedLatticePairs (SevenIndexConstraint ι V))} (hb : b ∈ l) :
    dual_lattice_submodule p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l) ≤ dual_lattice_submodule p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change dual_lattice_submodule p dep N y a ⊓ dual_lattice_submodule p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ t) ≤ dual_lattice_submodule p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

theorem uniform_complexity_add_bound {r : WeightedFiniteSupport ι V} {o : V} {dp : V → ι → ℝ} {R D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * bounded_complexity_of_uniform_implication p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (bounded_complexity_of_uniform_implication p dep N y r.S f.P + bounded_complexity_of_uniform_implication p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / R)
    (hP : ∀ f ∈ r.pl, bounded_complexity_of_uniform_implication p dep N y r.S f.P = D)
    (hz : ∀ f ∈ r.pl, bounded_complexity_of_uniform_implication p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * bounded_complexity_of_uniform_implication p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + 1 / R := by
  have e : (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (bounded_complexity_of_uniform_implication p dep N y r.S f.P + bounded_complexity_of_uniform_implication p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    sum_map_mul_constant r.pl (fun f => dp r.z f.ϖ * f.g)
      (fun f => bounded_complexity_of_uniform_implication p dep N y r.S f.P + bounded_complexity_of_uniform_implication p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [e] at hR
  exact hR

end tangent_finrank_eq_trdeg_of_adjoin_eq_top

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem prime_family_index_le (hn : 0 < n) (l : CompatibleLevelOperators ι κ φ s) : summand_degree ι κ φ n s l ≤ n := by
  rcases l with m | c | automorphy_factor_pow_ne_zero_and_continuous | wei_130 | u <;> simp [summand_degree] <;> omega

theorem inr_inr_inl_mem_level_indices (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : CompatibleLevelOperators ι κ φ s) ∈ (valuation_test_family κ i : Finset (CompatibleLevelOperators ι κ φ s)) := by
  simp [valuation_test_family]

theorem level_indices_mono {i j : Fin s} (h : j ≤ i) : (valuation_test_family κ j : Finset (CompatibleLevelOperators ι κ φ s)) ⊆ valuation_test_family κ i := by
  intro l hl
  rcases l with m | c | automorphy_factor_pow_ne_zero_and_continuous | ⟨j', m⟩ | u <;> simp [valuation_test_family] at hl ⊢
  exact hl.trans h

theorem base_indices_subset_level_indices (i : Fin s) : (compatible_level_operator_set κ : Finset (CompatibleLevelOperators ι κ φ s)) ⊆ valuation_test_family κ i := by
  intro l hl
  rcases l with m | c | automorphy_factor_pow_ne_zero_and_continuous | ⟨j', m⟩ | u <;> simp [valuation_test_family, compatible_level_operator_set] at hl ⊢

def level_polynomial_substitution {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) :
    CompatibleLevelOperators ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

def eval_auxiliary_family (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    CompatibleLevelOperators ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0

theorem eval_level_substitution {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : CompatibleLevelOperators ι κ φ s) :
    eval (fun a => w (e.symm a)) (level_polynomial_substitution e ρ u i l) = eval_auxiliary_family ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [level_polynomial_substitution, eval_auxiliary_family] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

theorem pointed_substitution_fin (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (derivation_pairing ι n s k + 1)) (l : CompatibleLevelOperators ι κ φ s) :
    integer_constraint_entry (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = eval_auxiliary_family ρ u i (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [integer_constraint_entry, eval_auxiliary_family]; split_ifs <;> rfl)

theorem auxiliary_eval_congruent_substitution (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : CompatibleLevelOperators ι κ φ s) :
    eval_auxiliary_family ρ u i z l ≡ integer_constraint_entry (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^ n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [eval_auxiliary_family, integer_constraint_entry]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _

theorem pointed_substitution_of_le (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : CompatibleLevelOperators ι κ φ s) (hl : l ∈ (valuation_test_family κ j : Finset (CompatibleLevelOperators ι κ φ s))) :
    integer_constraint_entry (s := s) (k := k) n z ρ u (.inr (.inl j)) l = integer_constraint_entry (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [valuation_test_family] at hl; simp [integer_constraint_entry, hl, hl.trans h])

theorem pointed_substitution_apply (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : CompatibleLevelOperators ι κ φ s) (hl : l ∈ (compatible_level_operator_set κ : Finset (CompatibleLevelOperators ι κ φ s))) :
    integer_constraint_entry (s := s) (k := k) n z ρ u (.inl ()) l = integer_constraint_entry (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [compatible_level_operator_set] at hl <;> rfl

theorem pointed_extension_preserves_relation (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ} (hy : congruent_at_prime p n y' (integer_constraint_entry (s := s) (k := k) n z ρ u))
    {v w : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)} {l : CompatibleLevelOperators ι κ φ s}
    (h : integer_constraint_entry (s := s) (k := k) n z ρ u v l = integer_constraint_entry (s := s) (k := k) n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ summand_degree ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (prime_family_index_le hn l))

end spec

section main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem constraint_entry_congruence (h1f : integer_witt_filtration_le_of_congr) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ}
    (hy : congruent_at_prime p n y' (integer_constraint_entry (s := s) (k := k) n z ρ u)) (i : Fin s) :
    dual_lattice_submodule p (summand_degree ι κ φ n s) N y' (level_operator_lattice_pairs (ι := ι) (φ := φ) (s := s) (k := k) κ n) ≤
      dual_lattice_submodule p (summand_degree ι κ φ n s) N y' (level_lattice_pair (ι := ι) (φ := φ) (k := k) κ n i) :=
  dual_atom_mono h1f (base_indices_subset_level_indices i) (fun l hl => pointed_extension_preserves_relation hn hy (pointed_substitution_apply z ρ u i l hl))

theorem constraint_congruence_transfer (h1f : integer_witt_filtration_le_of_congr) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ}
    (hy : congruent_at_prime p n y' (integer_constraint_entry (s := s) (k := k) n z ρ u)) {i j : Fin s} (h : j ≤ i) :
    dual_lattice_submodule p (summand_degree ι κ φ n s) N y' (level_lattice_pair (ι := ι) (φ := φ) (k := k) κ n j) ≤
      dual_lattice_submodule p (summand_degree ι κ φ n s) N y' (level_lattice_pair (ι := ι) (φ := φ) (k := k) κ n i) :=
  dual_atom_mono h1f (level_indices_mono h) (fun l hl => pointed_extension_preserves_relation hn hy (pointed_substitution_of_le z ρ u h l hl))

theorem level_polynomial_congruence (h1f : integer_witt_filtration_le_of_congr) (h2 : card_common_zeros_le_of_not_dvd) (hL : CountingScaleBounds ι κ φ n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) (hp : Pol_100.sz k < p) {N : ℝ} (hN : (Pol_100.sz k : ℝ) ≤ N)
    {y' : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ} (hy : congruent_at_prime p n y' (integer_constraint_entry (s := s) (k := k) n z ρ u))
    (i : Fin s) :
    dual_lattice_submodule p (summand_degree ι κ φ n s) N y' (map_111 (ι := ι) (φ := φ) (k := k) κ n i) ≤
      dual_lattice_submodule p (summand_degree ι κ φ n s) N y' (level_lattice_pair (ι := ι) (φ := φ) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < Pol_100.sz k := by exact_mod_cast (show 0 < Pol_100.sz k by have := Pol_100.exi_138 k; omega)
  have h_le_1119 : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have h_lt_654 : Pol_100.eq_zero_of_grid_vanishing (Fintype.card ι) n (polynomial_size_bound_5 k s) < p := lt_trans hL.eq_zero_of_grid_vanishing hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((polynomial_size_bound_5 k s : ℕ) : ℝ) * (period_point_functional k s * N) := by
    have h0 : (k : ℝ) / period_point_functional k s ≤ polynomial_size_bound_5 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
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
  intro q hq
  change (q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s)) ∈ weight_filtration_submodule (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
    (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (y' (.inr (.inl i)))) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) (period_point_functional k s * N)
  have hQ : (q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s)) ∈ weight_filtration_1 p (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 N :=
    mem_iff_support_weight_le.2 fun a ha => (mem_weighted_submodule_iff_support.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤ Pol_100.eq_zero_of_grid_vanishing (Fintype.card ι) n (polynomial_size_bound_5 k s)) →
      (q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s)) ∈ weight_filtration_submodule (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) fun l => eval ω (level_polynomial_substitution (Fintype.equivFin ι) ρ u i l)) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i))
        (period_point_functional k s * N + period_point_functional k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (max_101 ι n s k + 1) := fun m =>
      ⟨(ω (Fintype.equivFin ι m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (derivation_pairing ι n s k + 1) := lift_exponent_index g₀
    have hg : ∀ m, (g m : ℤ) = ω (Fintype.equivFin ι m) := fun m => Int.toNat_of_nonneg (hω _).1
    have h_loc_10146 : ω = fun a => (g ((Fintype.equivFin ι).symm a) : ℤ) := by
      funext a
      rw [hg, Equiv.apply_symm_apply]
    have exi_115 : ∀ l, eval ω (level_polynomial_substitution (Fintype.equivFin ι) ρ u i l) =
        integer_constraint_entry (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l := by
      intro l
      rw [pointed_substitution_fin, h_loc_10146]
      exact eval_level_substitution (Fintype.equivFin ι) ρ u i (fun m => (g m : ℤ)) l
    unfold map_111 at hq
    have hmem := dual_lattice_fold_le (p := p) (dep := summand_degree ι κ φ n s) (N := N) (y := y')
      (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ φ n s)) ∈ weight_filtration_submodule (summand_degree ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (y' (.inr (.inr (i, g))))) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) (2 * period_point_functional k s * N) at hmem
    have h3 := h1f p (summand_degree ι κ φ n s) (y' (.inr (.inr (i, g))))
      (fun l => eval ω (level_polynomial_substitution (Fintype.equivFin ι) ρ u i l)) (valuation_test_family κ i) (valuation_test_family κ i) (2 * period_point_functional k s * N)
      (fun l _ => by
        show y' (.inr (.inr (i, g))) l ≡ eval ω (level_polynomial_substitution (Fintype.equivFin ι) ρ u i l) [ZMOD (p : ℤ) ^ summand_degree ι κ φ n s l]
        rw [exi_115]
        exact (hy _ l).of_dvd (pow_dvd_pow _ (prime_family_index_le hn l))) subset_rfl hmem
    rwa [show 2 * period_point_functional k s * N = period_point_functional k s * N + period_point_functional k s * N by ring] at h3
  have key := h2 (Fintype.card ι) n (polynomial_size_bound_5 k s) p h_lt_654 (PrimeLocalAnalysis.padic_matrix_set_transform p) (CompatibleLevelOperators ι κ φ s) (summand_degree ι κ φ n s)
    (level_polynomial_substitution (Fintype.equivFin ι) ρ u i) k (valuation_test_family κ i) N (period_point_functional k s * N) (period_point_functional k s * N) q (prime_family_index_le hn) exists_weighted_homogeneous_monic_relation
    (mul_pos hθ h_le_1119) hM hQ hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine h1f p (summand_degree ι κ φ n s) (fun l => eval (fun a => z ((Fintype.equivFin ι).symm a))
    (level_polynomial_substitution (Fintype.equivFin ι) ρ u i l)) (y' (.inr (.inl i))) (valuation_test_family κ i) (valuation_test_family κ i) (period_point_functional k s * N)
    (fun l _ => ?_) subset_rfl key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (level_polynomial_substitution (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ summand_degree ι κ φ n s l]
  rw [eval_level_substitution]
  exact ((auxiliary_eval_congruent_substitution (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd
    (pow_dvd_pow _ (prime_family_index_le hn l))

end main

section regular_level_log_bounds

def degree_factor (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * assemble_modular_levels k)
def projection_relations_vanish (k s : ℕ) : ℝ := 1 / ((Pol_100.sz k : ℝ) * (tot_100 k s 1 * assemble_modular_levels k))

private theorem growth_bound_pos {k : ℕ} (hk : 1 ≤ k) : 0 < assemble_modular_levels k := by
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  unfold assemble_modular_levels
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos matrix_comparison_of_local_data 2))

theorem degree_constant_div_sq_le_one {k : ℕ} (hk : 1 ≤ k) : assemble_modular_levels k / (k : ℝ) ^ 2 ≤ 1 := by
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ val_151
  rw [div_le_one (by linarith)]
  unfold assemble_modular_levels
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

private theorem degree_coeff_bound_pos {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < tot_100 k s j := by
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  unfold tot_100
  rw [if_neg hj]
  apply mul_pos
  · unfold centralizer_commute_image
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) matrix_comparison_of_local_data))
  · exact pow_pos (div_pos (growth_bound_pos hk) (pow_pos matrix_comparison_of_local_data 2)) _

theorem polynomial_weight_one_le {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : tot_100 k s 1 ≤ tot_100 k s j := by
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  unfold tot_100
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold centralizer_commute_image; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (growth_bound_pos hk).le (sq_nonneg _)) (degree_constant_div_sq_le_one hk) (by omega)

end regular_level_log_bounds

theorem rational_representation_exists : exists_rational_representation := by
  intro h1 h1f h2 ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL z ρ u x p _ N y' dp dq hρ hu hp hN size_le_theta_pow hy factorial_smul_divided_power
    weight_difference_bound hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := growth_bound_pos hk
  have hc1 : 0 < tot_100 k s 1 := degree_coeff_bound_pos hk one_ne_zero
  have hlo_118 : (0 : ℝ) < Pol_100.sz k := by exact_mod_cast (show 0 < Pol_100.sz k by have := Pol_100.exi_138 k; omega)
  have hA : 0 ≤ degree_factor k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ projection_relations_vanish k s := (one_div_pos.2 (mul_pos hlo_118 (mul_pos hc1 he))).le
  let r : ℕ → ℝ := fun j =>
    if h : j < s then bounded_complexity_of_uniform_implication p (summand_degree ι κ φ n s) N y' (level_lattice_pair κ n ⟨j, h⟩) (coordinate_lattice_pair κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = bounded_complexity_of_uniform_implication p (summand_degree ι κ φ n s) N y' (level_lattice_pair κ n i) (coordinate_lattice_pair κ n x i) :=
    fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact comparison_cost_nonneg h1 _ _
    · exact le_rfl
  have h_loc_6240 : ∀ i : Fin s, bounded_complexity_of_uniform_implication p (summand_degree ι κ φ n s) N y' (level_lattice_pair κ n i) (level_operator_lattice_pairs κ n) = 0 :=
    fun i => complexity_eq_zero_of_submodule_le h1 (constraint_entry_congruence h1f hn hy i)
  have analytic_condition_12 : ∀ i j : Fin s, j ≤ i → bounded_complexity_of_uniform_implication p (summand_degree ι κ φ n s) N y' (level_lattice_pair κ n i) (level_lattice_pair κ n j) = 0 :=
    fun i j h => complexity_eq_zero_of_submodule_le h1 (constraint_congruence_transfer h1f hn hy h)
  have h_loc_22808 : ∀ i : Fin s, bounded_complexity_of_uniform_implication p (summand_degree ι κ φ n s) N y' (level_lattice_pair κ n i) (map_111 κ n i) = 0 :=
    fun i => complexity_eq_zero_of_submodule_le h1 (level_polynomial_congruence h1f h2 hL hk hn hρ hu hp hN hy i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      bounded_complexity_of_uniform_implication p (summand_degree ι κ φ n s) N y' (level_lattice_pair κ n i) (iterated_lattice_inf κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      exact (h_loc_6240 i).le
    | succ j ih =>
      intro hj
      have hi := i.2
      have hjs : j < s := by omega
      have hji : (⟨j, hjs⟩ : Fin s) ≤ i := show j ≤ (i : ℕ) by omega
      rw [iterated_lattice_inf, dif_pos hjs, Finset.sum_range_succ]
      refine (comparison_cost_inf_le_add h1 _ _ _).trans ?_
      have h2' := lattice_complexity_triangle (p := p) (dep := summand_degree ι κ φ n s) (N := N) (y := y') h1 (level_lattice_pair κ n i)
        (level_lattice_pair κ n ⟨j, hjs⟩) (coordinate_lattice_pair κ n x ⟨j, hjs⟩)
      rw [analytic_condition_12 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have exists_square_parameter_configuration : ∀ i : Fin s, r i ≤ degree_factor k * ∑ j ∈ Finset.range i, r j + projection_relations_vanish k s := by
    intro i
    rw [hrj i]
    have h_le_4991 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : bounded_complexity_of_uniform_implication p (summand_degree ι κ φ n s) N y' (level_lattice_pair κ n i) (iterated_lattice_inf κ n x i ⊓ map_111 κ n i ⊓ level_operator_lattice_pairs κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (comparison_cost_inf_le_add h1 _ _ _).trans ?_
      rw [h_loc_6240 i, add_zero]
      refine (comparison_cost_inf_le_add h1 _ _ _).trans ?_
      rw [h_loc_22808 i, add_zero]
      exact hpre i i le_rfl
    have hD0 := comparison_cost_nonneg (p := p) (dep := summand_degree ι κ φ n s) (N := N) (y := y') h1 (level_lattice_pair κ n i)
      (iterated_lattice_inf κ n x i ⊓ map_111 κ n i ⊓ level_operator_lattice_pairs κ n)
    have h_loc_24386 := comparison_cost_nonneg (p := p) (dep := summand_degree ι κ φ n s) (N := N) (y := y') h1 (level_lattice_pair κ n i) (coordinate_lattice_pair κ n x i)
    have hmem : paired_coordinate_data κ n x i (iterated_lattice_inf κ n x i) ∈ (paired_variable_data ι κ φ n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((paired_coordinate_data κ n x i (iterated_lattice_inf κ n x i)).pl.map fun f =>
        dp (paired_coordinate_data κ n x i (iterated_lattice_inf κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * real_polynomial_complexity_bound k s (i + 1) (x.2.2.1 i f) := by
      simp only [paired_coordinate_data, List.map_map, Function.comp_def, factorial_smul_divided_power]
      exact sum_filtered_list_eq_finset_sum _ _
    have h_loc_17530 : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * real_polynomial_complexity_bound k s (i + 1) (x.2.2.1 i f)) - degree_weight k s (i + 1) (lift_subspace_1 x i)) *
          bounded_complexity_of_uniform_implication p (summand_degree ι κ φ n s) N y' (level_lattice_pair κ n i) (coordinate_lattice_pair κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * real_polynomial_complexity_bound k s (i + 1) (x.2.2.1 i f)) *
          bounded_complexity_of_uniform_implication p (summand_degree ι κ φ n s) N y' (level_lattice_pair κ n i) (iterated_lattice_inf κ n x i ⊓ map_111 κ n i ⊓ level_operator_lattice_pairs κ n) + 1 / (Pol_100.sz k : ℝ) := by
      have h := uniform_complexity_add_bound (dep := summand_degree ι κ φ n s) (N := N) (y := y') (o := (.inl () : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)))
        (dp := dp) (R := (Pol_100.sz k : ℝ))
        (D := bounded_complexity_of_uniform_implication p (summand_degree ι κ φ n s) N y' (level_lattice_pair κ n i) (iterated_lattice_inf κ n x i ⊓ map_111 κ n i ⊓ level_operator_lattice_pairs κ n)) (hR _ hmem)
        (fun f hf => by obtain ⟨pair_eq_code_of_equality, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨pair_eq_code_of_equality, -, rfl⟩ := List.mem_map.1 hf
          exact complexity_eq_zero_of_submodule_le h1 (dual_atom_mono h1f (Finset.singleton_subset_iff.2 (inr_inr_inl_mem_level_indices i i pair_eq_code_of_equality))
            (fun l _ => Int.ModEq.refl _)))
      rw [hsum] at h
      exact h
    have h_loc_3796 := weight_difference_bound.2.1 i
    have h_loc_7884 := weight_difference_bound.2.2 i
    have hS0 : 0 ≤ ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * real_polynomial_complexity_bound k s (i + 1) (x.2.2.1 i f) :=
      Finset.sum_nonneg fun f hf => mul_nonneg (weight_difference_bound.1 i f (Finset.mem_filter.1 hf).2) (le_max_left _ _)
    have hc : tot_100 k s 1 ≤ tot_100 k s (i + 1) := polynomial_weight_one_le hk (by omega)
    have hcpos : 0 < tot_100 k s (i + 1) := degree_coeff_bound_pos hk (by omega)
    have lie_bracket_eq_zero_of_ne : assemble_modular_levels k ≠ 0 := he.ne'
    have h_ne_zero_1003 : tot_100 k s 1 ≠ 0 := hc1.ne'
    have hR' : (Pol_100.sz k : ℝ) ≠ 0 := hlo_118.ne'
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * real_polynomial_complexity_bound k s (i + 1) (x.2.2.1 i f)
    set X := bounded_complexity_of_uniform_implication p (summand_degree ι κ φ n s) N y' (level_lattice_pair κ n i) (coordinate_lattice_pair κ n x i)
    set D := bounded_complexity_of_uniform_implication p (summand_degree ι κ φ n s) N y' (level_lattice_pair κ n i) (iterated_lattice_inf κ n x i ⊓ map_111 κ n i ⊓ level_operator_lattice_pairs κ n)
    set WeightedIrreducibilityBounds := ∑ j ∈ Finset.range i, r j
    set c := tot_100 k s (i + 1)
    have h3 : c * assemble_modular_levels k * X ≤ c * (k : ℝ) ^ 2 / 3 * WeightedIrreducibilityBounds + 1 / (Pol_100.sz k : ℝ) := by
      have h4 : c * assemble_modular_levels k * X ≤ (S0 - degree_weight k s (i + 1) (lift_subspace_1 x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith) h_loc_24386
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * WeightedIrreducibilityBounds := mul_le_mul h_loc_7884 hD hD0 (by linarith)
      linarith
    have hce : 0 < c * assemble_modular_levels k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * assemble_modular_levels k * (degree_factor k * WeightedIrreducibilityBounds + projection_relations_vanish k s) = c * (k : ℝ) ^ 2 / 3 * WeightedIrreducibilityBounds + c / ((Pol_100.sz k : ℝ) * tot_100 k s 1) := by
      unfold degree_factor projection_relations_vanish
      field_simp
    have e2 : 1 / (Pol_100.sz k : ℝ) ≤ c / ((Pol_100.sz k : ℝ) * tot_100 k s 1) := by
      rw [div_le_div_iff₀ hlo_118 (mul_pos hlo_118 hc1)]
      nlinarith
    rw [e1]
    linarith
  have h_loc_17783 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + projection_relations_vanish k s ≤ (degree_factor k + 2) ^ j * projection_relations_vanish k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ degree_factor k * ∑ j' ∈ Finset.range j, r j' + projection_relations_vanish k s := exists_square_parameter_configuration ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ degree_factor k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := exists_square_parameter_configuration i
  have abv_100 := h_loc_17783 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left abv_100 (by linarith : (0 : ℝ) ≤ degree_factor k + 2)
  have h_loc_7462 : degree_weight_3 k s i / (Pol_100.sz k : ℝ) = (degree_factor k + 2) ^ ((i : ℕ) + 1) * projection_relations_vanish k s := by
    unfold degree_weight_3 degree_factor projection_relations_vanish
    rw [mul_one_div, div_div]
    ring
  rw [h_loc_7462, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]

end w_arith.ConstantTuple_1.PolynomialCoordinates_4
